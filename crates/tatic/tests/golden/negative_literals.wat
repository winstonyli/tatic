(module
  (func $f (param i64) (result i64)
    local.get 0
    i64.const -5
    i64.add
    i64.const -9223372036854775808
    i64.add
  )
  (export "f" (func $f))
)
