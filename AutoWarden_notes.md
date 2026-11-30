# AutoWarden chest-loot fix — стан і що робити далі

Сервер працює через Geyser, клієнтський реєстр `session.itemState.items` порожній,
тому `.definition` ніде нема — весь інвентар/скриню треба читати і рухати сирими пакетами.
Протокол переносу на цьому сервері — **item_stack_request / item_stack_response**
(підтверджено дампом, не inventory_transaction normal-move).

## Що вже підтверджено живим дампом (ContainerDump.js)

- `window_id` власного інвентаря — рядок `"inventory"`.
- `window_id` скрині — число, приходить в `container_open.window_id`, тип `"container"`.
- `container_close` обнуляє вікно.
- Предмет у `inventory_content.input[]` і `inventory_slot.item`:
  `{ network_id, count, metadata, has_stack_id, stack_id, block_runtime_id, extra: { has_nbt, nbt, can_place_on, can_destroy } }`.
- NBT-предмети (кастомний лут типу "Явная пыль") розпізнаються через
  `nbt.simplify(item.extra.nbt.nbt ?? item.extra.nbt).display.Name` / `.Lore`.
- Ресурси без NBT мають лише `network_id` (напр. id419, id425, id-739 на цьому сервері) —
  id сервер-залежні, хардкодити з інших серверів не можна.
- `item_stack_request` вихідний пакет, форма (знята з реального ручного перенесення):
  ```
  { requests: [{
      request_id: <негативний непарний, напр. -1, -3, -5...>,
      actions: [{
        type_id: "place",
        legacy_type_id: 1,
        count: N,
        source:      { slot_type: { container_id: "hotbar" | "container" | "inventory" }, slot: i, stack_id: <stack_id джерела> },
        destination: { slot_type: { container_id: "container" | "hotbar_and_inventory" | ... }, slot: j, stack_id: 0 }
      }],
      custom_names: [],
      cause: -1
  }] }
  ```
- `item_stack_response` приходить з `{ responses: [{ request_id, status: "ok" | "error", ... }] }`.
- Перший перенос (скриня слот 11 → інвентар слот 0) пройшов **ok**.
- Другий перенос (скриня слот 12 → інвентар слот 0) впав з `status:"error"`.

## Корінь помилки, яку зараз треба пофіксити

`AutoWardenFix.js` зараз шле кожен move в один і той самий `inv_slot` (бере перший
вільний слот по shadow-стану, визначеному ДО старту черги, і не оновлює його між
переносами). Після першого ok-переносу слот інвентаря вже зайнятий (там реально лежить
стопка з живим `stack_id`, присвоєним сервером), а другий запит досі шле
`destination.stack_id: 0` і той самий `inv_slot`, ніби слот порожній. Сервер це
відхиляє.

Також: `destination.stack_id` для порожнього слота — `0`, це підтверджено дампом, це
правильно. Проблема не у значенні stack_id, а в тому, що **другий запит цілить у слот,
який вже не порожній**, бо `inventory_slot`/`inventory_content` з оновленим станом ще не
встигли долетіти (або долетіли, але `freeInvSlot()` викликається один раз на job, а не
перед кожним переносом).

## Що робити

1. Перед КОЖНИМ окремим move (не один раз на весь job) заново викликати
   `freeInvSlot()` по актуальному shadow-стану інвентаря.
2. Не слати наступний `item_stack_request`, поки:
   - не прийшла `item_stack_response` з `status: ok` на попередній `request_id`, **і**
   - shadow-стан інвентаря (через `inventory_slot`/`inventory_content`) не показав
     предмет у цільовому слоті (звірка факту, а не просто довіра до "ok").
   Зараз код переходить до наступного переносу одразу по `ok` з response, не чекаючи
   підтвердження через `inventory_slot`. Є ризик гонки: response "ok" може прийти
   раніше за фактичне оновлення слота.
3. Якщо `freeInvSlot()` після виправлення №1 все одно повертає зайнятий слот (бо
   `inventory_slot` ще не прилетів) — почекати 1-2 тіки і перевірити ще раз, а не слати
   запит наосліп.
4. Один на 1-3 тіки затримка між переносами вже є (`moveDelayTicks`), лишити.
5. Зупинку на першій помилці (`job = null` при `status != ok`) — лишити, це свідомий
   захист від спаму запитів в анти-чит.

## Що НЕ треба робити

- Не повертатись до `ctl.moveItem` / клієнтського трекера — він мертвий, бо
  `itemState.items` порожній, це первинна причина всього бага.
- Не хардкодити id ресурсів з інших серверів (Collapse тощо) — вони сервер-залежні.
- Не намагатись заповнити `session.itemState.items` вручну без підтвердженого дампу
  формату ItemDefinition — ризиковано і непідтверджено, окрема гілка роботи, не плутати
  з цим фіксом.
