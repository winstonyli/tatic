(module
  (func $f (param i64) (result i64)
    (local $envtmp i32)
    (local $papenv i64)
    (local $diva i64)
    (local $divb i64)
    local.get 0
    i64.const 2
    i64.lt_s
    if (result i64)
      local.get 0
    else
      local.get 0
      i64.const 1
      i64.sub
      call $f
      local.get 0
      i64.const 2
      i64.sub
      call $f
      i64.add
    end
  )
  (export "f" (func $f))
)
