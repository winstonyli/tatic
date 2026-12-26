(module
  (func $f (param i64) (param i64) (result i64)
    local.get 0
    local.get 1
    i64.lt_s
    i64.extend_i32_u
    i64.const 0
    i64.ne
    if (result i64)
      local.get 0
      i64.const 2
      i64.mul
    else
      local.get 1
      i64.const 1
      i64.add
    end
  )
  (export "f" (func $f))
)
