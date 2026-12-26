(module
  (table $t0 1 funcref)
  (func $c0 (param i64) (result i64)
    loop $top (result i64)
      local.get 0
      i64.const 0
      i64.le_s
      i64.extend_i32_u
      i64.const 0
      i64.ne
      if (result i64)
        local.get 0
      else
        i64.const 0
        local.get 0
        i64.const 1
        i64.sub
        call $c1
        local.set 0
        br $top
      end
    end
  )
  (func $c1 (param i64) (param i64) (result i64)
    local.get 1
  )
  (func $f (param i64) (param i64) (result i64)
    (local i64)
    local.get 0
    call $c0
    local.set 2
    local.get 2
    i64.const 32
    i64.shr_u
    i32.wrap_i64
    local.get 1
    local.get 2
    i32.wrap_i64
    call_indirect $t0 (param i32) (param i64) (result i64)
  )
  (export "f" (func $f))
)
