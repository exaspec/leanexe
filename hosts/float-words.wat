;; Normalize only known float encodings. The binary32 ABI uses the low half of an i64.
;; The unsigned test in each width is LeanExe.ProofKit.NaNWords.test32 or test64.
(module
  (func (export "normalize32") (param i64) (result i64)
    (local $w i32)
    local.get 0 i32.wrap_i64 local.set $w
    i32.const 0x7fc00000
    local.get $w
    local.get $w i32.const 2 i32.mul i32.const 0xff000000 i32.gt_u
    select i64.extend_i32_u)
  (func (export "normalize64") (param i64) (result i64)
    i64.const 0x7ff8000000000000
    local.get 0
    local.get 0 i64.const 2 i64.mul i64.const 0xffe0000000000000 i64.gt_u
    select))
