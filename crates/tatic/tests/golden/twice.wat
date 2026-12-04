(module
  (table $t0 1 funcref)
  (func $f (param i64) (param i64) (result i64)
    (local i64)
    (local i64)
    local.get 0
    local.set 2
    local.get 2
    i64.const 32
    i64.shr_u
    i32.wrap_i64
    local.get 0
    local.set 3
    local.get 3
    i64.const 32
    i64.shr_u
    i32.wrap_i64
    local.get 1
    local.get 3
    i32.wrap_i64
    call_indirect $t0 (param i32) (param i64) (result i64)
    local.get 2
    i32.wrap_i64
    call_indirect $t0 (param i32) (param i64) (result i64)
  )
  (export "f" (func $f))
)
