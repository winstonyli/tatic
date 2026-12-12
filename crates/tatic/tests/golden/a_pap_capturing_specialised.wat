(module
  (func $f (param i64) (result i64)
    i64.const 7
    local.get 0
    i64.add
  )
  (export "f" (func $f))
)
