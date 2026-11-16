(module
  (func $f (param i64) (param i64) (result i64)
    (local $envtmp i32)
    (local $papenv i64)
    (local $diva i64)
    (local $divb i64)
    loop $top (result i64)
      local.get 0
      i64.const 0
      i64.eq
      if (result i64)
        local.get 1
      else
        local.get 1
        i64.const 0
        i64.eq
        if (result i64)
          local.get 0
        else
          local.get 1
          local.get 0
          local.get 1
          i64.rem_s
          local.set 1
          local.set 0
          br $top
        end
      end
    end
  )
  (export "f" (func $f))
)
