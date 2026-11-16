(module
  (type $ty2 (func (param i32) (param i64) (result i64)))
  (func $f (param i64) (param i64) (param i64) (result i64)
    (local i64)
    loop $top (result i64)
      local.get 0
      i64.const 0
      i64.le_s
      if (result i64)
        local.get 2
      else
        local.get 0
        i64.const 1
        i64.sub
        local.get 1
        local.get 1
        local.set 3
        local.get 3
        i64.const 32
        i64.shr_u
        i32.wrap_i64
        local.get 2
        local.get 3
        i32.wrap_i64
        call_indirect (type $ty2)
        local.set 2
        local.set 1
        local.set 0
        br $top
      end
    end
  )
  (export "f" (func $f))
)
