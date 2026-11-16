(module
  (table 1 funcref)
  (elem (i32.const 0) $c0)
  (func $c0 (param i64) (param i64) (result i64)
    (local $envtmp i32)
    (local $papenv i64)
    (local $diva i64)
    (local $divb i64)
    local.get 0
    local.get 1
    i64.add
  )
  (func $f (param i64) (param i64) (result i64)
    (local $envtmp i32)
    (local $papenv i64)
    (local $diva i64)
    (local $divb i64)
    loop $top (result i64)
      local.get 0
      i64.const 0
      i64.le_s
      if (result i64)
        local.get 1
      else
        local.get 0
        i64.const 1
        i64.sub
        local.get 1
        local.get 0
        call $c0
        local.set 1
        local.set 0
        br $top
      end
    end
  )
  (export "f" (func $f))
)
