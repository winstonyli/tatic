(module
  (memory 1 65535)
  (global $hp (mut i32) (i32.const 0))
  (func $alloc (param $n i32) (result i32)
    (local $base i32)
    (local $avail i32)
    global.get $hp
    local.set $base
    memory.size
    i32.const 65536
    i32.mul
    local.get $base
    i32.sub
    local.set $avail
    local.get $n
    local.get $avail
    i32.gt_u
    if
      local.get $n
      local.get $avail
      i32.sub
      i32.const 1
      i32.sub
      i32.const 16
      i32.shr_u
      i32.const 1
      i32.add
      memory.grow
      i32.const -1
      i32.eq
      if
      unreachable
      end
    end
    local.get $base
    local.get $n
    i32.add
    global.set $hp
    local.get $base
  )
  (export "hp" (global $hp))
  (export "memory" (memory 0))
  (table $t0 3 funcref)
  (elem (table $t0) (i32.const 1) func $c1)
  (elem (table $t0) (i32.const 2) func $c2)
  (func $c0 (param i64) (param i64) (result i64)
    (local i64)
    i64.const 0
    local.get 0
    i64.lt_s
    i64.extend_i32_u
    i64.const 0
    i64.ne
    if (result i64)
      i32.const 16
      call $alloc
      i64.extend_i32_u
      local.set 2
      local.get 2
      i32.wrap_i64
      local.get 1
      i64.store offset=0
      local.get 2
      i32.wrap_i64
      local.get 0
      i64.store offset=8
      local.get 2
      i64.const 32
      i64.shl
      i64.const 1
      i64.or
    else
      i32.const 16
      call $alloc
      i64.extend_i32_u
      local.set 2
      local.get 2
      i32.wrap_i64
      local.get 1
      i64.store offset=0
      local.get 2
      i32.wrap_i64
      local.get 0
      i64.store offset=8
      local.get 2
      i64.const 32
      i64.shl
      i64.const 2
      i64.or
    end
  )
  (func $c1 (param i32) (param i64) (result i64)
    local.get 0
    i64.load offset=8
    local.get 0
    i64.load offset=0
    i64.add
    local.get 1
    i64.add
  )
  (func $c2 (param i32) (param i64) (result i64)
    local.get 0
    i64.load offset=8
    local.get 0
    i64.load offset=0
    i64.sub
    local.get 1
    i64.add
  )
  (func $f (result i64)
    (local i64)
    i64.const 10
    i64.const 3
    call $c0
    local.set 0
    local.get 0
    i64.const 32
    i64.shr_u
    i32.wrap_i64
    i64.const 100
    local.get 0
    i32.wrap_i64
    call_indirect $t0 (param i32) (param i64) (result i64)
  )
  (export "f" (func $f))
)
