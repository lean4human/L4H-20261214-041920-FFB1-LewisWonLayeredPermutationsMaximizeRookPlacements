import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RookGraph

variable {α : Type} [DecidableEq α]

def Covers (E : α → α → Prop) (S T : Finset α) (R : α → α → Prop) : Prop :=
  (∀ i j, R i j → i ∈ S ∧ j ∈ T ∧ E i j) ∧
  (∀ i ∈ S, ∃! j, R i j) ∧
  (∀ j ∈ T, ∃! i, R i j)

noncomputable def ways (E : α → α → Prop) (S T : Finset α) : ℕ :=
  Nat.card {R // Covers E S T R}

variable {E R : α → α → Prop} {S T : Finset α} {a b : α}

def cutPair (R : α → α → Prop) (a b : α) (i j : α) : Prop :=
  i ≠ a ∧ j ≠ b ∧ R i j

def restore (R : α → α → Prop) (a b : α) (i j : α) : Prop :=
  (i = a ∧ j = b) ∨ R i j

theorem delete (h : Covers E S T R) (e : R a b) :
    Covers E (S.erase a) (T.erase b) (cutPair R a b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i j ⟨hi,hj,r⟩
    obtain ⟨si,tj,g⟩ := h.1 i j r
    exact ⟨Finset.mem_erase.mpr ⟨hi,si⟩,Finset.mem_erase.mpr ⟨hj,tj⟩,g⟩
  · intro i hi
    obtain ⟨ne,si⟩ := Finset.mem_erase.mp hi
    obtain ⟨j,r,u⟩ := h.2.1 i si
    have nj : j ≠ b := by
      rintro rfl
      exact ne ((h.2.2 j (h.1 _ _ r).2.1).unique r e)
    exact ⟨j, ⟨ne,nj,r⟩,fun k t => u k t.2.2⟩
  · intro j hj
    obtain ⟨ne,tj⟩ := Finset.mem_erase.mp hj
    obtain ⟨i,r,u⟩ := h.2.2 j tj
    have ni : i ≠ a := by
      rintro rfl
      exact ne ((h.2.1 i (h.1 _ _ r).1).unique r e)
    exact ⟨i, ⟨ni,ne,r⟩,fun k t => u k t.2.2⟩

theorem insert (ha : a ∈ S) (hb : b ∈ T) (g : E a b)
    (h : Covers E (S.erase a) (T.erase b) R) :
    Covers E S T (restore R a b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i j (⟨rfl,rfl⟩|r)
    · exact ⟨ha,hb,g⟩
    · obtain ⟨si,tj,f⟩ := h.1 i j r
      exact ⟨Finset.mem_of_mem_erase si,Finset.mem_of_mem_erase tj,f⟩
  · intro i hi
    by_cases eq : i = a
    · subst i
      refine ⟨b, Or.inl ⟨rfl,rfl⟩, ?_⟩
      rintro j (p|r)
      · exact p.2
      · exact ((Finset.mem_erase.mp (h.1 _ _ r).1).1 rfl).elim
    · obtain ⟨j,r,u⟩ := h.2.1 i (Finset.mem_erase.mpr ⟨eq,hi⟩)
      exact ⟨j,Or.inr r,fun k t => t.elim (fun p => (eq p.1).elim) (u k)⟩
  · intro j hj
    by_cases eq : j = b
    · subst j
      refine ⟨a, Or.inl ⟨rfl,rfl⟩, ?_⟩
      rintro i (p|r)
      · exact p.1
      · exact ((Finset.mem_erase.mp (h.1 _ _ r).2.1).1 rfl).elim
    · obtain ⟨i,r,u⟩ := h.2.2 j (Finset.mem_erase.mpr ⟨eq,hj⟩)
      exact ⟨i,Or.inr r,fun k t => t.elim (fun p => (eq p.2).elim) (u k)⟩

theorem restored (h : Covers E S T R) (e : R a b) :
    restore (cutPair R a b) a b = R := by
  funext i j
  apply propext
  constructor
  · rintro (⟨rfl,rfl⟩|p)
    · exact e
    · exact p.2.2
  · intro r
    by_cases hi : i = a
    · subst i
      exact Or.inl ⟨rfl,(h.2.1 _ (h.1 _ _ e).1).unique r e⟩
    · have hj : j ≠ b := by
        rintro rfl
        exact hi ((h.2.2 _ (h.1 _ _ e).2.1).unique r e)
      exact Or.inr ⟨hi,hj,r⟩

theorem cut_restored (h : Covers E (S.erase a) (T.erase b) R) :
    cutPair (restore R a b) a b = R := by
  funext i j
  apply propext
  constructor
  · rintro ⟨hi,_,p|r⟩
    · exact (hi p.1).elim
    · exact r
  · intro r
    exact ⟨(Finset.mem_erase.mp (h.1 _ _ r).1).1,
      (Finset.mem_erase.mp (h.1 _ _ r).2.1).1,Or.inr r⟩

def plug (ha : a ∈ S) :
    (Σ b : {b // b ∈ T ∧ E a b}, {R // Covers E (S.erase a) (T.erase b.val) R}) →
    {R // Covers E S T R} :=
  fun p => ⟨restore p.2.val a p.1.val, insert ha p.1.property.1 p.1.property.2 p.2.property⟩

theorem plug_bijective (ha : a ∈ S) :
    Function.Bijective (plug (E := E) (T := T) ha) := by
  constructor
  · rintro ⟨⟨b,hb⟩,⟨R,hR⟩⟩ ⟨⟨c,hc⟩,⟨U,hU⟩⟩ eq
    have he : restore R a b = restore U a c := congrArg Subtype.val eq
    have h : restore U a c a b := by
      rw [← he]
      exact Or.inl ⟨rfl,rfl⟩
    have bc : b = c :=
      ((insert ha hc.1 hc.2 hU).2.1 _ ha).unique h (Or.inl ⟨rfl,rfl⟩)
    subst c
    have hr : R = U := by
      rw [← cut_restored hR, he, cut_restored hU]
    subst U
    rfl
  · rintro ⟨R,hR⟩
    obtain ⟨b,r,_⟩ := hR.2.1 a ha
    exact ⟨⟨⟨b,(hR.1 _ _ r).2⟩,⟨cutPair R a b,delete hR r⟩⟩,Subtype.ext (restored hR r)⟩

theorem expand [Fintype α] (ha : a ∈ S) [DecidablePred (fun b => b ∈ T ∧ E a b)] :
    ways E S T =
    ∑ b : {b // b ∈ T ∧ E a b}, ways E (S.erase a) (T.erase b.val) := by
  classical
  unfold ways
  rw [← Nat.card_congr (Equiv.ofBijective _ (plug_bijective (E := E) (T := T) ha))]
  exact Nat.card_sigma

omit [DecidableEq α] in
theorem congr_edges {F : α → α → Prop}
    (h : ∀ i ∈ S, ∀ j ∈ T, E i j ↔ F i j) :
    ways E S T = ways F S T := by
  have e : Covers E S T = Covers F S T := by
    funext Q
    apply propext
    constructor
    · rintro ⟨r,u,v⟩
      refine ⟨?_,u,v⟩
      intro i j p
      obtain ⟨hi,hj,g⟩ := r i j p
      exact ⟨hi,hj,(h i hi j hj).mp g⟩
    · rintro ⟨r,u,v⟩
      refine ⟨?_,u,v⟩
      intro i j p
      obtain ⟨hi,hj,g⟩ := r i j p
      exact ⟨hi,hj,(h i hi j hj).mpr g⟩
  unfold ways
  rw [e]

omit [DecidableEq α] in
theorem flip_ways (E : α → α → Prop) (S T : Finset α) :
    ways E S T = ways (fun j i => E i j) T S := by
  apply Nat.card_congr
  exact {
    toFun := fun ⟨R,h⟩ => ⟨fun j i => R i j,fun j i p =>
      ⟨(h.1 _ _ p).2.1,(h.1 _ _ p).1,(h.1 _ _ p).2.2⟩,h.2.2,h.2.1⟩
    invFun := fun ⟨R,h⟩ => ⟨fun j i => R i j,fun j i p =>
      ⟨(h.1 _ _ p).2.1,(h.1 _ _ p).1,(h.1 _ _ p).2.2⟩,h.2.2,h.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem expand_set [Fintype α] (ha : a ∈ S) [DecidablePred (E a)] :
    ways E S T =
      ∑ b ∈ T.filter (E a), ways E (S.erase a) (T.erase b) := by
  classical
  rw [expand ha]
  exact (Finset.sum_subtype (T.filter (E a)) (fun _ => Finset.mem_filter)
    (fun b => ways E (S.erase a) (T.erase b))).symm

theorem split_row [Fintype α] {F : α → α → Prop} (ha : a ∈ S)
    (same : ∀ i, i ≠ a → ∀ j, E i j ↔ F i j)
    (sub : ∀ j, F a j → E a j) [DecidablePred (fun j => E a j ∧ ¬ F a j)] :
    ways E S T = ways F S T +
      ∑ j ∈ T.filter (fun j => E a j ∧ ¬ F a j), ways F (S.erase a) (T.erase j) := by
  classical
  rw [expand_set (E := E) ha, expand_set (E := F) ha]
  have eq (j : α) : ways E (S.erase a) (T.erase j) = ways F (S.erase a) (T.erase j) :=
    congr_edges (fun i hi k _ => same i (Finset.mem_erase.mp hi).1 k)
  simp_rw [eq]
  have fs : (T.filter (E a)).filter (F a) = T.filter (F a) := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,sub j h.2⟩,h.2⟩⟩
  have rest : (T.filter (E a)).filter (fun j => ¬ F a j) =
      T.filter (fun j => E a j ∧ ¬ F a j) := by
    ext j
    simp only [Finset.mem_filter,and_assoc]
  rw [← Finset.sum_filter_add_sum_filter_not (T.filter (E a)) (F a), fs, rest]

-- Each eligible occurrence contributes once, including equal images under a later map.
def picks {β : Type} (p : β → Bool) : List β → List (List β)
  | [] => []
  | x :: xs =>
    let tail := (picks p xs).map (List.cons x)
    if p x then xs :: tail else tail

theorem sum_picks (p : α → Bool) (xs : List α) (h : xs.Nodup)
    (f : List α → ℕ) :
    ((picks p xs).map f).sum =
      ∑ j ∈ xs.toFinset.filter (fun j => p j), f (xs.erase j) := by
  induction xs generalizing f with
  | nil => simp [picks]
  | cons a xs ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp h
    have e : (((picks p xs).map (List.cons a)).map f).sum =
        ∑ j ∈ xs.toFinset.filter (fun j => p j), f ((a :: xs).erase j) := by
      rw [List.map_map, ih hd]
      apply Finset.sum_congr rfl
      intro j hj
      have ne : a ≠ j := by
        rintro rfl
        exact ha (List.mem_toFinset.mp (Finset.mem_filter.mp hj).1)
      simp [List.erase_cons_tail,ne]
    rw [List.toFinset_cons,Finset.filter_insert]
    have no : a ∉ xs.toFinset.filter (fun j => p j) := by simp [ha]
    by_cases hp : p a
    · simp only [picks,hp,ite_true,List.map_cons,List.sum_cons,e,
        Finset.sum_insert no,List.erase_cons_head]
    · simp only [picks,hp,Bool.false_eq_true,ite_false,e]

def live (E : α → α → Prop) (r c : List α) (i j : α) : Prop :=
  E i j ∧ (i ∈ r ∨ j ∈ c)

noncomputable def residual (E : α → α → Prop) (r c u v : List α) : ℕ :=
  ways (live E r c) (r ++ u).toFinset (c ++ v).toFinset

theorem residual_flip (E : α → α → Prop) (r c u v : List α) :
    residual E r c u v = residual (fun j i => E i j) c r v u := by
  unfold residual
  rw [flip_ways]
  exact congr_edges (fun _ _ _ _ => and_congr_right (fun _ => or_comm))

theorem step_row [Fintype α] [DecidableRel E] (a : α) (r c u v : List α)
    (hr : (a :: r ++ u).Nodup) (hc : (c ++ v).Nodup) :
    residual E (a :: r) c u v = residual E r c (a :: u) v +
      ((picks (fun j => decide (E a j)) v).map (residual E r c u)).sum := by
  classical
  have ha : a ∉ r ++ u := (List.nodup_cons.mp hr).1
  have ar : a ∉ r := fun h => ha (List.mem_append_left _ h)
  have cv := List.nodup_append.mp hc
  rw [sum_picks _ _ cv.2.1]
  unfold residual
  have h0 : a ∈ ((a :: r) ++ u).toFinset := by simp
  have same : ∀ i, i ≠ a → ∀ j, live E (a :: r) c i j ↔ live E r c i j := by
    intro i hi j
    simp [live,hi]
  have sub : ∀ j, live E r c a j → live E (a :: r) c a j := by
    intro j hj
    exact ⟨hj.1,Or.inl (by simp)⟩
  rw [split_row (E := live E (a :: r) c) (F := live E r c) (T := (c ++ v).toFinset) h0 same sub]
  congr 1
  · have q : ((a :: r) ++ u).toFinset = (r ++ a :: u).toFinset := by
      ext i
      simp
    rw [q]
  · have q : ((c ++ v).toFinset.filter (fun j => live E (a :: r) c a j ∧ ¬live E r c a j)) =
        v.toFinset.filter (fun j => decide (E a j)) := by
      ext j
      by_cases h : j ∈ c
      · have hn : j ∉ v := fun hv => cv.2.2 j h j hv rfl
        simp [live,h,hn]
      · simp [live,h,ar,and_comm]
    rw [q]
    apply Finset.sum_congr rfl
    intro j hj
    have jv := List.mem_toFinset.mp (Finset.mem_filter.mp hj).1
    have jc : j ∉ c := fun h => cv.2.2 j h j jv rfl
    have q1 : ((a :: r) ++ u).toFinset.erase a = (r ++ u).toFinset := by
      rw [List.cons_append,List.toFinset_cons,Finset.erase_insert (by simpa using ha)]
    have q2 : (c ++ v).toFinset.erase j = (c ++ v.erase j).toFinset := by
      rw [← List.erase_append_right v jc]
      ext k
      simp only [Finset.mem_erase,List.mem_toFinset,hc.mem_erase_iff]
    rw [q1,q2]

theorem step_col [Fintype α] [DecidableRel E] (b : α) (r c u v : List α)
    (hr : (r ++ u).Nodup) (hc : (b :: c ++ v).Nodup) :
    residual E r (b :: c) u v = residual E r c u (b :: v) +
      ((picks (fun i => decide (E i b)) u).map (fun us => residual E r c us v)).sum := by
  let F := fun j i => E i j
  let _ : DecidableRel F := fun j i => inferInstanceAs (Decidable (E i j))
  rw [residual_flip,step_row (E := F) _ _ _ _ _ hc hr]
  congr 1
  · exact (residual_flip E r c u (b :: v)).symm
  · have h : residual F c r v = fun us => residual E r c us v := by
      funext us
      exact (residual_flip E r c us v).symm
    rw [h]

theorem residual_empty (E : α → α → Prop) :
    residual E [] [] [] [] = 1 := by
  unfold residual ways
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun _ _ => False, ?_⟩, ?_⟩
  · simp [Covers]
  · rintro ⟨R,h⟩
    apply Subtype.ext
    change R = fun _ _ => False
    funext i j
    exact propext ⟨fun e => by simpa using (h.1 _ _ e).1,False.elim⟩

theorem dead_row (E : α → α → Prop) (r c u v : List α) (i : α)
    (hi : i ∈ u) (hu : i ∉ r) (dead : ∀ j ∈ c, ¬ E i j) :
    residual E r c u v = 0 := by
  unfold residual ways
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨?_⟩
  rintro ⟨R,h⟩
  obtain ⟨j,e,_⟩ := h.2.1 i (by simp [hi])
  have g := (h.1 _ _ e).2.2
  exact dead j (g.2.resolve_left hu) g.1

theorem dead_col (E : α → α → Prop) (r c u v : List α) (j : α)
    (hj : j ∈ v) (hv : j ∉ c) (dead : ∀ i ∈ r, ¬ E i j) :
    residual E r c u v = 0 := by
  rw [residual_flip]
  exact dead_row _ _ _ _ _ j hj hv dead

-- Low bit first, in order of the unprocessed vertices on the opposite side.
def mask {β : Type} (p : β → Bool) : List β → ℕ
  | [] => 0
  | x :: xs => 2 * mask p xs + if p x then 1 else 0

theorem mask_low {β : Type} (p : β → Bool) (x : β) (xs : List β) :
    decide (mask p (x :: xs) % 2 = 1) = p x := by
  cases h : p x <;> simp [mask,h,Nat.add_mod]

theorem mask_shift {β : Type} (p : β → Bool) (x : β) (xs : List β) :
    mask p (x :: xs) / 2 = mask p xs := by
  rw [mask]
  split <;> omega

theorem mask_zero {β : Type} (p : β → Bool) (xs : List β) :
    mask p xs = 0 ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    cases h : p x <;> simp [mask,h,ih]

theorem picks_map {β γ : Type} (f : β → γ) (p : γ → Bool) (xs : List β) :
    picks p (xs.map f) = (picks (p ∘ f) xs).map (List.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p (f x) <;> simp [picks,ih,hx,Function.comp_def]

def bits (E : α → α → Prop) [DecidableRel E] (c u : List α) : List ℕ :=
  u.map (fun i => mask (fun j => decide (E i j)) c)

def shift (l : List ℕ) := l.map (fun k => k / 2)

def choose (l : List ℕ) :=
  (picks (fun k => decide (k % 2 = 1)) l).map shift

omit [DecidableEq α] in
theorem bits_shift [DecidableRel E] (b : α) (c u : List α) :
    shift (bits E (b :: c) u) = bits E c u := by
  simp [bits,shift,Function.comp_def,mask_shift]

omit [DecidableEq α] in
theorem bits_choose [DecidableRel E] (b : α) (c u : List α) :
    choose (bits E (b :: c) u) =
      (picks (fun i => decide (E i b)) u).map (bits E c) := by
  unfold choose bits
  rw [picks_map]
  simp only [Function.comp_def,mask_low,List.map_map]
  exact List.map_congr_left (fun x _ => bits_shift (E := E) b c x)

abbrev State := List ℕ × List ℕ
abbrev Table := List (State × ℕ)

def readScore (t : Table) (s : State) : Option ℕ :=
  if 0 ∈ s.1 ∨ 0 ∈ s.2 then some 0 else t.lookup s

def addScores : List (Option ℕ) → Option ℕ
  | [] => some 0
  | x :: xs => x.bind (fun n => (addScores xs).map (n + ·))

def advance (col : Bool) (m : ℕ) (s : State) : List State :=
  if col then
    (shift s.1, m :: s.2) :: (choose s.1).map (fun u => (u,s.2))
  else
    (m :: s.1, shift s.2) :: (choose s.2).map (fun v => (s.1,v))

def validStep (col : Bool) (m : ℕ) (t next : Table) : Bool :=
  t.all (fun e => addScores ((advance col m e.1).map (readScore next)) == some e.2)

theorem sum_agrees {β : Type} (l : List β) (f : β → Option ℕ) (g : β → ℕ)
    (h : ∀ a ∈ l, ∀ n, f a = some n → g a = n)
    (n : ℕ) (hn : addScores (l.map f) = some n) : (l.map g).sum = n := by
  induction l generalizing n with
  | nil => simpa [addScores,eq_comm] using hn
  | cons a l ih =>
    cases e : f a with
    | none => simp [addScores,e] at hn
    | some k =>
      cases d : addScores (l.map f) with
      | none => simp [addScores,e,d] at hn
      | some j =>
        have r := ih (fun x hx => h x (by simp [hx])) j d
        simp only [List.map_cons,List.sum_cons,h a (by simp) k e,r]
        simpa [addScores,e,d] using hn

theorem picks_sublist {β : Type} (p : β → Bool) (l x : List β)
    (h : x ∈ picks p l) : x.Sublist l := by
  induction l generalizing x with
  | nil => simp [picks] at h
  | cons a l ih =>
    have t : x = l ∨ x ∈ (picks p l).map (List.cons a) := by
      cases e : p a <;> simp [picks,e] at h <;> simp [h]
    rcases t with rfl|t
    · exact List.Sublist.cons _ (List.Sublist.refl _)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp t
    exact List.Sublist.cons_cons _ (ih y hy)

theorem lookup_found (t : Table) (s : State) (n : ℕ) (h : t.lookup s = some n) :
    (s,n) ∈ t := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    rcases a with ⟨k,v⟩
    by_cases e : s = k
    · subst k
      simp [List.lookup] at h
      simp [h]
    · have se : (s == k) = false := by simp [e]
      simp [List.lookup,se] at h
      exact List.mem_cons_of_mem _ (ih h)

abbrev back (E : α → α → Prop) (j i : α) := E i j

instance backDec (E : α → α → Prop) [d : DecidableRel E] : DecidableRel (back E) :=
  fun j i => d i j

def encode (E : α → α → Prop) [DecidableRel E] (r c u v : List α) : State :=
  (bits E c u, bits (back E) r v)

def Correct (E : α → α → Prop) [DecidableRel E] (r c : List α) (t : Table) : Prop :=
  ∀ u v, (r ++ u).Nodup → (c ++ v).Nodup →
    ∀ n, readScore t (encode E r c u v) = some n → residual E r c u v = n

theorem prove_table [DecidableRel E] (r c : List α) (t : Table)
    (f : ∀ u v, (r ++ u).Nodup → (c ++ v).Nodup →
      ∀ n, (encode E r c u v,n) ∈ t → residual E r c u v = n) :
    Correct E r c t := by
  intro u v hr hc n h
  unfold readScore at h
  split at h
  next dead =>
    have hn : 0 = n := Option.some.inj h
    rw [← hn]
    rcases dead with d | d
    · obtain ⟨i,hi,hz⟩ := List.mem_map.mp d
      exact dead_row E r c u v i hi (fun k => (List.nodup_append.mp hr).2.2 i k i hi rfl)
        (fun j hj => of_decide_eq_false ((mask_zero _ _).mp hz j hj))
    · obtain ⟨j,hj,hz⟩ := List.mem_map.mp d
      exact dead_col E r c u v j hj (fun k => (List.nodup_append.mp hc).2.2 j k j hj rfl)
        (fun i hi => of_decide_eq_false ((mask_zero _ _).mp hz i hi))
  next => exact f u v hr hc n (lookup_found _ _ _ h)

def finalTable : Table := [(([],[]),1)]

theorem final_correct [DecidableRel E] : Correct E [] [] finalTable := by
  apply prove_table
  intro u v _ _ n h
  simp [finalTable,encode,bits] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  exact residual_empty E

theorem correct_row [Fintype α] [DecidableRel E] (a : α) {r c : List α} {t next : Table}
    (tail : Correct E r c next)
    (ok : validStep false (mask (fun j => decide (E a j)) c) t next = true) :
    Correct E (a :: r) c t := by
  apply prove_table
  intro u v hr hc n hn
  have e := beq_iff_eq.mp (List.all_eq_true.mp ok _ hn)
  let ps := picks (fun j => decide (E a j)) v
  let jobs : List (List α × List α) := (a :: u,v) :: ps.map (fun vs => (u,vs))
  have he : addScores (jobs.map (fun x => readScore next (encode E r c x.1 x.2))) = some n := by
    simp only [advance,encode,Bool.false_eq_true,ite_false,bits_shift,bits_choose] at e
    simpa only [jobs,ps,List.map_cons,List.map_map,Function.comp_def,encode,bits,
      List.map_cons,back] using e
  have hs := sum_agrees jobs (fun x => readScore next (encode E r c x.1 x.2))
    (fun x => residual E r c x.1 x.2) ?_ n he
  · rw [step_row a r c u v hr hc]
    simpa only [jobs,ps,List.map_cons,List.map_map,Function.comp_def,List.sum_cons] using hs
  · intro x hx k hk
    rcases List.mem_cons.mp hx with rfl | hx
    · exact tail _ _ ((List.perm_middle).nodup_iff.mpr hr) hc k hk
    · obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp hx
      have sub : vs.Sublist v := picks_sublist _ _ _ hv
      exact tail _ _ (List.nodup_cons.mp hr).2 (hc.sublist (sub.append_left c)) k hk

theorem correct_col [Fintype α] [DecidableRel E] (a : α) {r c : List α} {t next : Table}
    (tail : Correct E r c next)
    (ok : validStep true (mask (fun i => decide (E i a)) r) t next = true) :
    Correct E r (a :: c) t := by
  apply prove_table
  intro u v hr hc n hn
  have e := beq_iff_eq.mp (List.all_eq_true.mp ok _ hn)
  let ps := picks (fun i => decide (E i a)) u
  let jobs : List (List α × List α) := (u,a :: v) :: ps.map (fun us => (us,v))
  have he : addScores (jobs.map (fun x => readScore next (encode E r c x.1 x.2))) = some n := by
    simp only [advance,encode,ite_true,bits_shift,bits_choose] at e
    simpa only [jobs,ps,List.map_cons,List.map_map,Function.comp_def,encode,bits,
      List.map_cons,back] using e
  have hs := sum_agrees jobs (fun x => readScore next (encode E r c x.1 x.2))
    (fun x => residual E r c x.1 x.2) ?_ n he
  · rw [step_col a r c u v hr hc]
    simpa only [jobs,ps,List.map_cons,List.map_map,Function.comp_def,List.sum_cons] using hs
  · intro x hx k hk
    rcases List.mem_cons.mp hx with rfl | hx
    · exact tail _ _ hr ((List.perm_middle).nodup_iff.mpr hc) k hk
    · obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp hx
      have sub : vs.Sublist u := picks_sublist _ _ _ hv
      exact tail _ _ (hr.sublist (sub.append_left r)) (List.nodup_cons.mp hc).2 k hk


theorem recover [DecidableRel E] {r c : List α} {t : Table} {n : ℕ}
    (hr : r.Nodup) (hc : c.Nodup) (good : Correct E r c t)
    (answer : readScore t ([],[]) = some n) :
    ways E r.toFinset c.toFinset = n := by
  have h := good [] [] (by simpa using hr) (by simpa using hc) n answer
  have eq : ways E r.toFinset c.toFinset = ways (live E r c) r.toFinset c.toFinset := by
    apply congr_edges
    intro i hi j _
    simp [live,List.mem_toFinset.mp hi]
  rw [eq]
  simpa [residual] using h

inductive Verified : List (Bool × ℕ) → Table → Prop where
  | done : Verified [] finalTable
  | more {b : Bool} {m : ℕ} {ops : List (Bool × ℕ)} {t next : Table}
      (tail : Verified ops next) (ok : validStep b m t next = true) :
      Verified ((b,m) :: ops) t

def fits (E : α → α → Prop) [DecidableRel E] :
    List (Bool × ℕ) → List α → List α → Bool
  | [], r, c => r.isEmpty && c.isEmpty
  | (false,m) :: ops, a :: r, c =>
    (mask (fun j => decide (E a j)) c == m) && fits E ops r c
  | (true,m) :: ops, r, b :: c =>
    (mask (fun i => decide (E i b)) r == m) && fits E ops r c
  | _, _, _ => false

theorem Verified.sound [Fintype α] [DecidableRel E] {ops : List (Bool × ℕ)}
    {t : Table} (cert : Verified ops t) {r c : List α}
    (h : fits E ops r c = true) : Correct E r c t := by
  induction cert generalizing r c with
  | done =>
    simp [fits] at h
    obtain ⟨rfl,rfl⟩ := h
    exact final_correct
  | @more b m ops t next tail ok ih =>
    cases b
    · cases r with
      | nil => simp [fits] at h
      | cons a r =>
        simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
        exact correct_row a (ih h.2) (h.1.symm ▸ ok)
    · cases c with
      | nil => simp [fits] at h
      | cons b c =>
        simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
        exact correct_col b (ih h.2) (h.1.symm ▸ ok)

abbrev Record := (Bool × ℕ) × Table

def firstTable (xs : List Record) := (xs.head?.map Prod.snd).getD finalTable

def verifiedSteps : List Record → Bool
  | [] => true
  | ((b,m),t) :: xs => validStep b m t (firstTable xs) && verifiedSteps xs

theorem verify_all (xs : List Record) (ok : verifiedSteps xs = true) :
    Verified (xs.map Prod.fst) (firstTable xs) := by
  induction xs with
  | nil => exact Verified.done
  | cons x xs ih =>
    rcases x with ⟨⟨b,m⟩,t⟩
    rw [verifiedSteps, Bool.and_eq_true] at ok
    exact Verified.more (ih ok.2) ok.1

end RookGraph
