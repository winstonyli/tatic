(module
  (func $f (param i64) (result i64)
    i64.const 3
    i64.const 4
    i64.add
    local.get 0
    i64.add
  )
  (export "f" (func $f))
)
