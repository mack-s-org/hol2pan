(*
  hol2panArena: Zero-GC Flat Bounded Data Structures (`btable` & `bvec`)
  for hol2pan v2.

  Represented as flat HOL4 records of fixed-width `word64` slots (16 `word64`
  slots for `btable`: 8 key slots `k0..k7` for `tx_id` finality + 8 value/balance
  slots `v0..v7`), passed directly through the already-proved Pancake register/loop
  semantics in `hol2panCore`, `hol2panV2Core`, `panFrame64Runner`, and
  `panBaremetalCompose` with ZERO heap allocation, ZERO GC, and explicit
  deterministic `CapacityFull` / `ArenaDuplicate` handling.
*)
Theory hol2panArena
Ancestors
  hol2panCore hol2panV2Core words arithmetic
Libs
  preamble blastLib

(* ---- 1. Explicit Capacity / Duplicate Status Enum ---- *)

Datatype:
  arena_status = ArenaOk | ArenaDuplicate | CapacityFull
End

Definition arena_status_v_def:
  arena_status_v ArenaOk        = w64_v 0w ∧
  arena_status_v ArenaDuplicate = w64_v 1w ∧
  arena_status_v CapacityFull   = w64_v 2w
End

Theorem shape_of_arena_status_v[simp]:
  ∀st. shape_of (arena_status_v st) = One
Proof
  Cases \\ simp [arena_status_v_def, w64_v_def, panSemTheory.shape_of_def]
QED

(* ---- 2. Flat 16-Slot Bounded Table (8 tx_id keys + 8 value/balance slots) ---- *)

(*
  16 `word64` slots total:
    - `k0..k7` : 8 `tx_id` finality key slots (`0w` denotes an empty slot)
    - `v0..v7` : 8 associated balance / value slots
  Translated automatically by `hol2panTransLib` into a flat 16-word Pancake struct.
*)
Datatype:
  btable = <|
    k0 : word64; k1 : word64; k2 : word64; k3 : word64;
    k4 : word64; k5 : word64; k6 : word64; k7 : word64;
    v0 : word64; v1 : word64; v2 : word64; v3 : word64;
    v4 : word64; v5 : word64; v6 : word64; v7 : word64
  |>
End

Definition btab_empty_def:
  btab_empty : btable = <|
    k0 := 0w; k1 := 0w; k2 := 0w; k3 := 0w;
    k4 := 0w; k5 := 0w; k6 := 0w; k7 := 0w;
    v0 := 0w; v1 := 0w; v2 := 0w; v3 := 0w;
    v4 := 0w; v5 := 0w; v6 := 0w; v7 := 0w
  |>
End

Definition btab_lookup_def:
  btab_lookup (t:btable) (k:word64) : bool # word64 =
    if k = 0w then (F, 0w)
    else if t.k0 = k then (T, t.v0)
    else if t.k1 = k then (T, t.v1)
    else if t.k2 = k then (T, t.v2)
    else if t.k3 = k then (T, t.v3)
    else if t.k4 = k then (T, t.v4)
    else if t.k5 = k then (T, t.v5)
    else if t.k6 = k then (T, t.v6)
    else if t.k7 = k then (T, t.v7)
    else (F, 0w)
End

Definition btab_mem_def:
  btab_mem (t:btable) (k:word64) : bool =
    if k = 0w then F
    else (t.k0 = k) ∨ (t.k1 = k) ∨ (t.k2 = k) ∨ (t.k3 = k) ∨
         (t.k4 = k) ∨ (t.k5 = k) ∨ (t.k6 = k) ∨ (t.k7 = k)
End

Definition btab_insert_def:
  btab_insert (t:btable) (k:word64) (v:word64) : btable # arena_status =
    if k = 0w then (t, ArenaDuplicate)
    else if (t.k0 = k) ∨ (t.k1 = k) ∨ (t.k2 = k) ∨ (t.k3 = k) ∨
            (t.k4 = k) ∨ (t.k5 = k) ∨ (t.k6 = k) ∨ (t.k7 = k) then
      (t, ArenaDuplicate)
    else if t.k0 = 0w then (t with <| k0 := k; v0 := v |>, ArenaOk)
    else if t.k1 = 0w then (t with <| k1 := k; v1 := v |>, ArenaOk)
    else if t.k2 = 0w then (t with <| k2 := k; v2 := v |>, ArenaOk)
    else if t.k3 = 0w then (t with <| k3 := k; v3 := v |>, ArenaOk)
    else if t.k4 = 0w then (t with <| k4 := k; v4 := v |>, ArenaOk)
    else if t.k5 = 0w then (t with <| k5 := k; v5 := v |>, ArenaOk)
    else if t.k6 = 0w then (t with <| k6 := k; v6 := v |>, ArenaOk)
    else if t.k7 = 0w then (t with <| k7 := k; v7 := v |>, ArenaOk)
    else (t, CapacityFull)
End

Theorem btab_mem_iff_lookup:
  ∀t k. btab_mem t k ⇔ FST (btab_lookup t k)
Proof
  rw [btab_mem_def, btab_lookup_def]
QED

Theorem btab_props:
  (∀k. btab_lookup btab_empty k = (F, 0w)) ∧
  (∀t k v. k ≠ 0w ∧ SND (btab_insert t k v) = ArenaOk ⇒
           btab_lookup (FST (btab_insert t k v)) k = (T, v)) ∧
  (∀t k v k'. k ≠ 0w ∧ k' ≠ k ∧ SND (btab_insert t k v) = ArenaOk ⇒
              btab_lookup (FST (btab_insert t k v)) k' = btab_lookup t k') ∧
  (∀t k v. btab_mem t k ⇒ btab_insert t k v = (t, ArenaDuplicate)) ∧
  (∀t k v. k ≠ 0w ∧ ¬btab_mem t k ∧
           t.k0 ≠ 0w ∧ t.k1 ≠ 0w ∧ t.k2 ≠ 0w ∧ t.k3 ≠ 0w ∧
           t.k4 ≠ 0w ∧ t.k5 ≠ 0w ∧ t.k6 ≠ 0w ∧ t.k7 ≠ 0w ⇒
           btab_insert t k v = (t, CapacityFull))
Proof
  rpt conj_tac
  >- rw [btab_empty_def, btab_lookup_def]
  >- (
    rpt strip_tac \\ gvs [btab_insert_def]
    \\ Cases_on `t.k0 = k ∨ t.k1 = k ∨ t.k2 = k ∨ t.k3 = k ∨
                 t.k4 = k ∨ t.k5 = k ∨ t.k6 = k ∨ t.k7 = k` >- gvs []
    \\ gvs []
    \\ Cases_on `t.k0 = 0w` >- gvs [btab_lookup_def]
    \\ Cases_on `t.k1 = 0w` >- gvs [btab_lookup_def]
    \\ Cases_on `t.k2 = 0w` >- gvs [btab_lookup_def]
    \\ Cases_on `t.k3 = 0w` >- gvs [btab_lookup_def]
    \\ Cases_on `t.k4 = 0w` >- gvs [btab_lookup_def]
    \\ Cases_on `t.k5 = 0w` >- gvs [btab_lookup_def]
    \\ Cases_on `t.k6 = 0w` >- gvs [btab_lookup_def]
    \\ Cases_on `t.k7 = 0w` >- gvs [btab_lookup_def]
    \\ gvs [])
  >- (
    rpt strip_tac \\ `k ≠ k'` by metis_tac [] \\ gvs [btab_insert_def]
    \\ Cases_on `t.k0 = k ∨ t.k1 = k ∨ t.k2 = k ∨ t.k3 = k ∨
                 t.k4 = k ∨ t.k5 = k ∨ t.k6 = k ∨ t.k7 = k` >- gvs []
    \\ gvs []
    \\ Cases_on `t.k0 = 0w` >- (gvs [] \\ rw [btab_lookup_def])
    \\ Cases_on `t.k1 = 0w` >- (gvs [] \\ rw [btab_lookup_def])
    \\ Cases_on `t.k2 = 0w` >- (gvs [] \\ rw [btab_lookup_def])
    \\ Cases_on `t.k3 = 0w` >- (gvs [] \\ rw [btab_lookup_def])
    \\ Cases_on `t.k4 = 0w` >- (gvs [] \\ rw [btab_lookup_def])
    \\ Cases_on `t.k5 = 0w` >- (gvs [] \\ rw [btab_lookup_def])
    \\ Cases_on `t.k6 = 0w` >- (gvs [] \\ rw [btab_lookup_def])
    \\ Cases_on `t.k7 = 0w` >- (gvs [] \\ rw [btab_lookup_def])
    \\ gvs [])
  >- (rpt strip_tac \\ gvs [btab_mem_def, btab_insert_def])
  >- (rpt strip_tac \\ gvs [btab_mem_def, btab_insert_def])
QED

(* ---- 3. Flat Bounded Vector (`bvec`, 8 `word64` slots + `bv_len`) ---- *)

Datatype:
  bvec = <|
    bv_len : word64;
    e0 : word64; e1 : word64; e2 : word64; e3 : word64;
    e4 : word64; e5 : word64; e6 : word64; e7 : word64
  |>
End

Definition bvec_empty_def:
  bvec_empty : bvec = <|
    bv_len := 0w;
    e0 := 0w; e1 := 0w; e2 := 0w; e3 := 0w;
    e4 := 0w; e5 := 0w; e6 := 0w; e7 := 0w
  |>
End

Definition bvec_get_def:
  bvec_get (bv:bvec) (idx:word64) : bool # word64 =
    if ¬(idx <₊ bv.bv_len) then (F, 0w)
    else if idx = 0w then (T, bv.e0)
    else if idx = 1w then (T, bv.e1)
    else if idx = 2w then (T, bv.e2)
    else if idx = 3w then (T, bv.e3)
    else if idx = 4w then (T, bv.e4)
    else if idx = 5w then (T, bv.e5)
    else if idx = 6w then (T, bv.e6)
    else if idx = 7w then (T, bv.e7)
    else (F, 0w)
End

Definition bvec_push_def:
  bvec_push (bv:bvec) (x:word64) : bvec # arena_status =
    if bv.bv_len = 0w then (bv with <| bv_len := 1w; e0 := x |>, ArenaOk)
    else if bv.bv_len = 1w then (bv with <| bv_len := 2w; e1 := x |>, ArenaOk)
    else if bv.bv_len = 2w then (bv with <| bv_len := 3w; e2 := x |>, ArenaOk)
    else if bv.bv_len = 3w then (bv with <| bv_len := 4w; e3 := x |>, ArenaOk)
    else if bv.bv_len = 4w then (bv with <| bv_len := 5w; e4 := x |>, ArenaOk)
    else if bv.bv_len = 5w then (bv with <| bv_len := 6w; e5 := x |>, ArenaOk)
    else if bv.bv_len = 6w then (bv with <| bv_len := 7w; e6 := x |>, ArenaOk)
    else if bv.bv_len = 7w then (bv with <| bv_len := 8w; e7 := x |>, ArenaOk)
    else (bv, CapacityFull)
End

Theorem bvec_props:
  (∀idx. bvec_get bvec_empty idx = (F, 0w)) ∧
  (∀bv x. bv.bv_len <₊ 8w ⇒
          SND (bvec_push bv x) = ArenaOk ∧
          (FST (bvec_push bv x)).bv_len = bv.bv_len + 1w ∧
          bvec_get (FST (bvec_push bv x)) bv.bv_len = (T, x)) ∧
  (∀bv x. ¬(bv.bv_len <₊ 8w) ⇒ bvec_push bv x = (bv, CapacityFull))
Proof
  rpt conj_tac
  >- simp [bvec_empty_def, bvec_get_def]
  >- (
    rpt strip_tac
    \\ `bv.bv_len = 0w ∨ bv.bv_len = 1w ∨ bv.bv_len = 2w ∨ bv.bv_len = 3w ∨
        bv.bv_len = 4w ∨ bv.bv_len = 5w ∨ bv.bv_len = 6w ∨ bv.bv_len = 7w` by
         blastLib.FULL_BBLAST_TAC
    \\ rw [bvec_push_def, bvec_get_def])
  \\ rpt strip_tac
  \\ `bv.bv_len ≠ 0w ∧ bv.bv_len ≠ 1w ∧ bv.bv_len ≠ 2w ∧ bv.bv_len ≠ 3w ∧
      bv.bv_len ≠ 4w ∧ bv.bv_len ≠ 5w ∧ bv.bv_len ≠ 6w ∧ bv.bv_len ≠ 7w` by (
       rpt strip_tac \\ fs [])
  \\ simp [bvec_push_def]
QED
