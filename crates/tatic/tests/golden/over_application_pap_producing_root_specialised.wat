(module
  (func $f (result i64)
    i64.const 5
    i64.const 10
    i64.mul
    i64.const 3
    i64.add
  )
  (export "f" (func $f))
)
