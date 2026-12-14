import Target
import GridCountCore
import Board2
import Board3
import Board4
import Board5
import Board6
import Board7
import Board8
import Board9

abbrev GridSlot (n : ℕ) := Fin n × Bool

def GridSide {n : ℕ} (b : Bool) (x y : Fin n) : Prop :=
  if b then x < y else y < x

def GridLine {n : ℕ} (x : Fin n) (P : Fin n → Prop) : Prop :=
  ((∃ i, i < x) → ∃! i, i < x ∧ P i) ∧
  ((∃ i, x < i) → ∃! i, x < i ∧ P i)

def GridLegal {n : ℕ} (w : Equiv.Perm (Fin n)) (s : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ s, p.2 ≠ w p.1) ∧
  (∀ i, GridLine (w i) (fun j => (i,j) ∈ s)) ∧
  (∀ j, GridLine (w.symm j) (fun i => (i,j) ∈ s))

def GridEdge {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : GridSlot n) : Prop :=
  GridSide a.2 (w a.1) b.1 ∧ GridSide b.2 (w.symm b.1) a.1

def GridPerfect {n : ℕ} (w : Equiv.Perm (Fin n)) (R : GridSlot n → GridSlot n → Prop) : Prop :=
  (∀ a b, R a b → GridEdge w a b) ∧
  (∀ a, (∃ j, GridSide a.2 (w a.1) j) → ∃! b, R a b) ∧
  (∀ b, (∃ i, GridSide b.2 (w.symm b.1) i) → ∃! a, R a b)

theorem GridSide.ne {n : ℕ} {b : Bool} {x y : Fin n} (h : GridSide b x y) : y ≠ x := by
  cases b
  · exact ne_of_lt h
  · exact ne_of_gt h

theorem GridSide.unique {n : ℕ} {x y : Fin n} (h : y ≠ x) :
    ∃! b, GridSide b x y := by
  rcases lt_or_gt_of_ne h with l | l
  · refine ⟨false, l, ?_⟩
    rintro (_|_) h'
    · rfl
    · exact (lt_asymm l h').elim
  · refine ⟨true, l, ?_⟩
    rintro (_|_) h'
    · exact (lt_asymm l h').elim
    · rfl

theorem GridLine.lift {n : ℕ} {x : Fin n} {P : Fin n → Prop}
    (h : GridLine x P) (b : Bool) (hb : ∃ i, GridSide b x i) :
    ∃! i, GridSide b x i ∧ P i := by
  cases b
  · exact h.1 hb
  · exact h.2 hb

theorem GridLine.attach {n : ℕ} {P : Fin n → Prop} {u : Fin n}
    (h : ∃! i, P i) (g : Fin n → Fin n) (hne : ∀ i, P i → u ≠ g i) :
    ∃! a : GridSlot n, P a.1 ∧ GridSide a.2 (g a.1) u := by
  obtain ⟨i, hi, he⟩ := h
  obtain ⟨b, hb, be⟩ := GridSide.unique (hne i hi)
  refine ⟨(i,b), ⟨hi,hb⟩, ?_⟩
  rintro ⟨j,c⟩ ⟨hj,hc⟩
  have : j = i := he j hj
  subst j
  exact Prod.ext rfl (be c hc)

def GridEncode {n : ℕ} (w : Equiv.Perm (Fin n)) (s : Finset (Fin n × Fin n))
    (a b : GridSlot n) : Prop := GridEdge w a b ∧ (a.1,b.1) ∈ s

theorem GridEncode.perfect {n : ℕ} {w : Equiv.Perm (Fin n)} {s : Finset (Fin n × Fin n)}
    (h : GridLegal w s) : GridPerfect w (GridEncode w s) := by
  refine ⟨fun _ _ r => r.1, ?_, ?_⟩
  · rintro ⟨i,b⟩ hb
    have e := GridLine.attach (u := i) ((h.2.1 i).lift b hb) w.symm (by
      intro j hj eq
      exact hj.1.ne (by rw [eq, Equiv.apply_symm_apply]))
    simpa only [GridEncode, GridEdge, and_assoc, and_left_comm, and_comm] using e
  · rintro ⟨j,b⟩ hb
    have e := GridLine.attach (u := j) ((h.2.2 j).lift b hb) w (by
      intro i hi eq
      exact hi.1.ne (by rw [eq, Equiv.symm_apply_apply]))
    simpa only [GridEncode, GridEdge, and_assoc, and_left_comm, and_comm] using e

noncomputable def GridDecode {n : ℕ} (R : GridSlot n → GridSlot n → Prop) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => ∃ b c, R (p.1,b) (p.2,c))

theorem GridDecode.mem {n : ℕ} {R : GridSlot n → GridSlot n → Prop} {i j : Fin n} :
    (i,j) ∈ GridDecode R ↔ ∃ b c, R (i,b) (j,c) := by
  classical
  simp [GridDecode]

theorem GridSide.eq {n : ℕ} {b c : Bool} {x y : Fin n}
    (h : GridSide b x y) (g : GridSide c x y) : b = c :=
  (GridSide.unique h.ne).unique h g

theorem GridEncode.decode {n : ℕ} {w : Equiv.Perm (Fin n)}
    {R : GridSlot n → GridSlot n → Prop} (h : GridPerfect w R) :
    GridEncode w (GridDecode R) = R := by
  funext a b
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  apply propext
  constructor
  · rintro ⟨⟨hi,hj⟩,hp⟩
    obtain ⟨u,v,hv⟩ := GridDecode.mem.mp hp
    obtain ⟨e,f⟩ := h.1 _ _ hv
    have hu : x = u := hi.eq e
    have ht : y = v := hj.eq f
    subst u v
    exact hv
  · exact fun e => ⟨h.1 _ _ e, GridDecode.mem.mpr ⟨x,y,e⟩⟩

theorem GridDecode.encode {n : ℕ} {w : Equiv.Perm (Fin n)}
    {s : Finset (Fin n × Fin n)} (h : GridLegal w s) :
    GridDecode (GridEncode w s) = s := by
  ext ⟨i,j⟩
  rw [GridDecode.mem]
  constructor
  · rintro ⟨_,_,_,e⟩
    exact e
  · intro e
    have hne : j ≠ w i := h.1 _ e
    have hin : i ≠ w.symm j := fun eq => hne (by rw [eq, Equiv.apply_symm_apply])
    obtain ⟨x,hx⟩ := (GridSide.unique hne).exists
    obtain ⟨y,hy⟩ := (GridSide.unique hin).exists
    exact ⟨x,y,⟨hx,hy⟩,e⟩

theorem GridLine.project {n : ℕ} {x : Fin n} {P : Fin n → Prop}
    (h : ∀ b : Bool, (∃ i, GridSide b x i) → ∃! i, GridSide b x i ∧ P i) :
    GridLine x P :=
  ⟨h false, h true⟩

theorem GridDecode.legal {n : ℕ} {w : Equiv.Perm (Fin n)}
    {R : GridSlot n → GridSlot n → Prop} (h : GridPerfect w R) :
    GridLegal w (GridDecode R) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ e
    obtain ⟨x,y,r⟩ := GridDecode.mem.mp e
    exact (h.1 _ _ r).1.ne
  · intro i
    apply GridLine.project
    intro b hb
    obtain ⟨⟨j,c⟩,r,u⟩ := h.2.1 (i,b) hb
    refine ⟨j, ⟨(h.1 _ _ r).1, GridDecode.mem.mpr ⟨b,c,r⟩⟩, ?_⟩
    rintro k ⟨hk,he⟩
    obtain ⟨x,y,e⟩ := GridDecode.mem.mp he
    have eq : b = x := hk.eq (h.1 _ _ e).1
    subst x
    exact congrArg Prod.fst (u (k,y) e)
  · intro j
    apply GridLine.project
    intro b hb
    obtain ⟨⟨i,c⟩,r,u⟩ := h.2.2 (j,b) hb
    refine ⟨i, ⟨(h.1 _ _ r).2, GridDecode.mem.mpr ⟨c,b,r⟩⟩, ?_⟩
    rintro k ⟨hk,he⟩
    obtain ⟨x,y,e⟩ := GridDecode.mem.mp he
    have eq : b = y := hk.eq (h.1 _ _ e).2
    subst y
    exact congrArg Prod.fst (u (k,x) e)

noncomputable def GridEquiv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    {s // GridLegal w s} ≃ {R // GridPerfect w R} where
  toFun s := ⟨GridEncode w s.val, GridEncode.perfect s.property⟩
  invFun R := ⟨GridDecode R.val, GridDecode.legal R.property⟩
  left_inv s := Subtype.ext (GridDecode.encode s.property)
  right_inv R := Subtype.ext (GridEncode.decode R.property)

noncomputable def GridCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card {R // GridPerfect w R}

theorem GridCount.eq {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Nat.card {s // GridLegal w s} = GridCount w :=
  Nat.card_congr (GridEquiv w)

def GridExampleFn : Fin 17 → Fin 17 :=
  ![4,3,2,1,0,7,6,5,8,11,10,9,16,15,14,13,12]

theorem GridExampleFn.inv : ∀ i, GridExampleFn (GridExampleFn i) = i := by decide

def GridExample : Equiv.Perm (Fin 17) :=
  ⟨GridExampleFn, GridExampleFn, GridExampleFn.inv, GridExampleFn.inv⟩

def GridCandidateFn (k : Fin 8) (i : Fin 17) : Fin 17 :=
  let m := k.val + 1
  ⟨if i.val < m then m - 1 - i.val
   else if 17 - m ≤ i.val then 17 - m + (17 - 1 - i.val)
   else i.val, by split_ifs <;> omega⟩

theorem GridCandidateFn.inv (k : Fin 8) (i : Fin 17) :
    GridCandidateFn k (GridCandidateFn k i) = i := by
  apply Fin.ext
  simp only [GridCandidateFn]
  split_ifs <;> omega

def GridCandidate (k : Fin 8) : Equiv.Perm (Fin 17) :=
  ⟨GridCandidateFn k, GridCandidateFn k, GridCandidateFn.inv k, GridCandidateFn.inv k⟩

def GridBenchmarks : Fin 8 → ℕ :=
  ![1,268435457,1129869140869,40084566933905,103460138813701,
    65555327816657,18356098793509,2824217777825]

noncomputable def GridNodes {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (GridSlot n) := by
  classical
  exact Finset.univ.filter (fun a => ∃ j, GridSide a.2 (w a.1) j)

theorem GridNodes.mem {n : ℕ} (w : Equiv.Perm (Fin n)) (a : GridSlot n) :
    a ∈ GridNodes w ↔ ∃ j, GridSide a.2 (w a.1) j := by
  classical
  simp [GridNodes]

theorem GridCount.ways {n : ℕ} (w : Equiv.Perm (Fin n)) :
    GridCount w = RookGraph.ways (GridEdge w) (GridNodes w) (GridNodes w.symm) := by
  have eq : GridPerfect w = RookGraph.Covers (GridEdge w) (GridNodes w) (GridNodes w.symm) := by
    funext R
    apply propext
    constructor
    · intro h
      refine ⟨?_,fun i hi => h.2.1 i ((GridNodes.mem _ _).mp hi),
        fun j hj => h.2.2 j ((GridNodes.mem _ _).mp hj)⟩
      intro i j r
      have g := h.1 i j r
      exact ⟨(GridNodes.mem _ _).mpr ⟨_,g.1⟩,(GridNodes.mem _ _).mpr ⟨_,g.2⟩,g⟩
    · intro h
      exact ⟨fun i j r => (h.1 i j r).2.2,
        fun i hi => h.2.1 i ((GridNodes.mem _ _).mpr hi),
        fun j hj => h.2.2 j ((GridNodes.mem _ _).mpr hj)⟩
  unfold GridCount RookGraph.ways
  rw [eq]

theorem GridBelow {n : ℕ} {P : Fin n → Fin n → Prop}
    (row : ∀ i, GridLine i (P i)) (col : ∀ j, GridLine j (fun i => P i j))
    (i j : Fin n) (lt : j < i) : P i j ↔ i.val = j.val + 1 := by
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
    obtain ⟨k,⟨hk,r⟩,u⟩ := (row i).1 ⟨j,lt⟩
    have step : i.val = k.val + 1 := by
      by_contra h
      let t : Fin n := ⟨k.val+1, by omega⟩
      have ti : t < i := by change k.val + 1 < i.val; omega
      have kt : k < t := by change k.val < k.val + 1; omega
      have other := (ih t ti k kt).mpr rfl
      have eq := ((col k).2 ⟨i,hk⟩).unique ⟨hk,r⟩ ⟨kt,other⟩
      exact (ne_of_lt ti) eq.symm
    constructor
    · intro p
      have eq : j = k := u j ⟨lt,p⟩
      rw [eq,step]
    · intro e
      have eq : j = k := by omega
      exact eq.symm ▸ r

theorem GridIdentity {n : ℕ} : GridCount (Equiv.refl (Fin n)) = 1 := by
  rw [← GridCount.eq, Nat.card_eq_one_iff_exists]
  let A (i j : Fin n) : Prop := i.val = j.val + 1 ∨ j.val = i.val + 1
  let s := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1.val = p.2.val + 1 ∨ p.2.val = p.1.val + 1)
  have mem (i j : Fin n) : (i,j) ∈ s ↔ A i j := by simp [s,A]
  have line (i : Fin n) : GridLine i (A i) := by
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨⟨i.val-1,by omega⟩, ?_, ?_⟩
      · change i.val - 1 < i.val ∧ (i.val = i.val - 1 + 1 ∨ i.val - 1 = i.val + 1)
        omega
      · rintro k ⟨hk,h⟩
        unfold A at h
        apply Fin.ext
        change k.val = i.val - 1
        omega
    · rintro ⟨j,hj⟩
      refine ⟨⟨i.val+1,by omega⟩, ?_, ?_⟩
      · change i.val < i.val + 1 ∧ (i.val = i.val + 1 + 1 ∨ i.val + 1 = i.val + 1)
        omega
      · rintro k ⟨hk,h⟩
        unfold A at h
        apply Fin.ext
        change k.val = i.val + 1
        omega
  have valid : GridLegal (Equiv.refl (Fin n)) s := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i,j⟩ h
      have e := (mem i j).mp h
      change j ≠ i
      unfold A at e
      omega
    · intro i
      simpa only [GridLine,mem,Equiv.refl_apply] using line i
    · intro j
      simpa only [GridLine,mem,A,Equiv.refl_symm,Equiv.refl_apply,or_comm] using line j
  refine ⟨⟨s,valid⟩, ?_⟩
  rintro ⟨t,h⟩
  apply Subtype.ext
  change t = s
  ext ⟨i,j⟩
  rw [mem]
  have row : ∀ i, GridLine i (fun j => (i,j) ∈ t) := h.2.1
  have col : ∀ j, GridLine j (fun i => (i,j) ∈ t) := h.2.2
  rcases lt_trichotomy i j with l|l|l
  · rw [GridBelow (P := fun x y => (y,x) ∈ t) col row j i l]
    unfold A
    omega
  · subst j
    have ne : (i,i) ∉ t := fun p => h.1 _ p rfl
    simp [ne,A]
  · rw [GridBelow (P := fun x y => (x,y) ∈ t) row col i j l]
    unfold A
    omega

theorem GridFirst : GridCount (GridCandidate 0) = GridBenchmarks 0 := by
  have eq : GridCandidate 0 = Equiv.refl (Fin 17) := by
    apply Equiv.ext
    change ∀ i, GridCandidateFn 0 i = i
    decide
  rw [eq, GridIdentity]
  rfl

theorem GridCompare
    (witness : GridCount GridExample = 104476798194769)
    (bounds : ∀ k : Fin 8, k ≠ 0 → GridCount (GridCandidate k) = GridBenchmarks k) :
    ¬ wishpool_target_prop := by
  intro h
  obtain ⟨w,hw,hmax⟩ := h 17 (by decide)
  rcases hw with ⟨e,_⟩ | ⟨_,m,hm,hm',hform⟩
  · exact absurd e (by decide)
  let k : Fin 8 := ⟨m-1,by omega⟩
  have hk : k.val + 1 = m := Nat.sub_add_cancel hm
  have heq : w = GridCandidate k := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    change (w i).val = (GridCandidateFn k i).val
    simp only [GridCandidateFn, hk, hform]
  have e : Nat.card {s // GridLegal GridExample s} ≤ Nat.card {s // GridLegal w s} :=
    hmax GridExample
  have bound : GridCount (GridCandidate k) = GridBenchmarks k := by
    by_cases hz : k = 0
    · rw [hz]
      exact GridFirst
    · exact bounds k hz
  rw [GridCount.eq, GridCount.eq, heq, witness, bound] at e
  have less : ∀ j, GridBenchmarks j < 104476798194769 := by decide
  exact Nat.not_le_of_gt (less k) e

instance GridSide.dec {n : ℕ} (b : Bool) (i j : Fin n) : Decidable (GridSide b i j) := by
  unfold GridSide
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> infer_instance

instance GridEdge.dec {n : ℕ} (w : Equiv.Perm (Fin n)) : DecidableRel (GridEdge w) :=
  by
    intro a b
    unfold GridEdge
    infer_instance

theorem GridCert (w : Equiv.Perm (Fin 17)) (r c : List (GridSlot 17))
    {ops : List (Bool × ℕ)} {t : RookGraph.Table} {n : ℕ}
    (cert : RookGraph.Verified ops t)
    (hr : r.Nodup) (hc : c.Nodup)
    (rs : ∀ a : GridSlot 17, a ∈ r ↔ ∃ j, GridSide a.2 (w a.1) j)
    (cs : ∀ a : GridSlot 17, a ∈ c ↔ ∃ j, GridSide a.2 (w.symm a.1) j)
    (edge : RookGraph.fits (GridEdge w) ops r c = true)
    (value : RookGraph.readScore t ([],[]) = some n) :
    GridCount w = n := by
  have re : GridNodes w = r.toFinset := by
    ext a
    rw [GridNodes.mem,List.mem_toFinset,rs]
  have ce : GridNodes w.symm = c.toFinset := by
    ext a
    rw [GridNodes.mem,List.mem_toFinset,cs]
  rw [GridCount.ways,re,ce]
  exact RookGraph.recover hr hc (cert.sound edge) value

theorem GridProof2 : GridCount (GridCandidate 1) = GridBenchmarks 1 :=
  GridCert (GridCandidate 1) Board2.rows Board2.cols Board2.ok0
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem GridProof3 : GridCount (GridCandidate 2) = GridBenchmarks 2 :=
  GridCert (GridCandidate 2) Board3.rows Board3.cols Board3.ok0
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem GridProof4 : GridCount (GridCandidate 3) = GridBenchmarks 3 :=
  GridCert (GridCandidate 3) Board4.rows Board4.cols Board4.ok0
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem GridProof5 : GridCount (GridCandidate 4) = GridBenchmarks 4 :=
  GridCert (GridCandidate 4) Board5.rows Board5.cols Board5.ok0
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem GridProof6 : GridCount (GridCandidate 5) = GridBenchmarks 5 :=
  GridCert (GridCandidate 5) Board6.rows Board6.cols Board6.ok0
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem GridProof7 : GridCount (GridCandidate 6) = GridBenchmarks 6 :=
  GridCert (GridCandidate 6) Board7.rows Board7.cols Board7.ok0
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem GridProof8 : GridCount (GridCandidate 7) = GridBenchmarks 7 :=
  GridCert (GridCandidate 7) Board8.rows Board8.cols Board8.ok0
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem GridProof9 : GridCount GridExample = 104476798194769 :=
  GridCert GridExample Board9.rows Board9.cols Board9.ok0
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  apply GridCompare GridProof9
  intro k hk
  fin_cases k
  · exact (hk rfl).elim
  · exact GridProof2
  · exact GridProof3
  · exact GridProof4
  · exact GridProof5
  · exact GridProof6
  · exact GridProof7
  · exact GridProof8
