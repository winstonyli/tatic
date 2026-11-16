(module
  (type $ty2 (func (param i32) (param i64) (result i64)))
  (func $f (param i64) (param i64) (result i64)
    (local $envtmp i32)
    (local $papenv i64)
    (local $diva i64)
    (local $divb i64)
    local.get 0
    i64.const 32
    i64.shr_u
    i32.wrap_i64
    local.get 0
    i64.const 32
    i64.shr_u
    i32.wrap_i64
    local.get 1
    local.get 0
    i32.wrap_i64
    call_indirect (type $ty2)
    local.get 0
    i32.wrap_i64
    call_indirect (type $ty2)
  )
  (export "f" (func $f))
)
