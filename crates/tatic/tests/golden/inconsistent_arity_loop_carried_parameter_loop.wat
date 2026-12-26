(module
  (table $t0 2 funcref)
  (elem (table $t0) (i32.const 1) func $c1)
  (table $t1 1 funcref)
  (func $c0 (param i64) (param i64) (param i64) (result i64)
    (local i64)
    loop $top (result i64)
      i64.const 1
      i64.const 0
      i64.lt_s
      i64.extend_i32_u
      i64.const 0
      i64.ne
      if (result i64)
        local.get 1
        local.set 3
        local.get 3
        i64.const 32
        i64.shr_u
        i32.wrap_i64
        local.get 2
        local.get 3
        i32.wrap_i64
        call_indirect $t0 (param i32) (param i64) (result i64)
        local.set 3
        local.get 3
        i64.const 32
        i64.shr_u
        i32.wrap_i64
        i64.const 999
        local.get 3
        i32.wrap_i64
        call_indirect $t1 (param i32) (param i64) (result i64)
      else
        local.get 0
        i64.const 0
        i64.le_s
        i64.extend_i32_u
        i64.const 0
        i64.ne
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
          call_indirect $t0 (param i32) (param i64) (result i64)
          local.set 2
          local.set 1
          local.set 0
          br $top
        end
      end
    end
  )
  (func $c1 (param i32) (param i64) (result i64)
    local.get 1
    i64.const 1
    i64.add
  )
  (func $f (result i64)
    i64.const 150
    i64.const 0
    i64.const 32
    i64.shl
    i64.const 1
    i64.or
    i64.const 0
    call $c0
  )
  (export "f" (func $f))
)
