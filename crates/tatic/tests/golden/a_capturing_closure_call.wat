(module
  (func $c0 (param i64) (param i64) (result i64)
    local.get 0
    local.get 1
    i64.add
  )
  (func $f (param i64) (result i64)
    local.get 0
    i64.const 5
    return_call $c0
  )
  (export "f" (func $f))
)
