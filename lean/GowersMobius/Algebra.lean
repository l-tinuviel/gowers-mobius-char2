/-
  GowersMobius.Algebra
  Zero-dependency algebraic core + exact integer Cauchy-Schwarz & finite sums.
-/

namespace GowersMobius

/-- Minimal abelian group typeclass. -/
class AbGroup (A : Type u) extends Zero A, Add A, Neg A, Sub A where
  add_assoc : ∀ a b c : A, (a + b) + c = a + (b + c)
  zero_add : ∀ a : A, 0 + a = a
  add_zero : ∀ a : A, a + 0 = a
  add_comm : ∀ a b : A, a + b = b + a
  neg_add_cancel : ∀ a : A, (-a) + a = 0
  sub_eq_add_neg : ∀ a b : A, a - b = a + (-b)

/-- Minimal commutative ring typeclass. -/
class CRing (R : Type u) extends AbGroup R, One R, Mul R where
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c

/-- Characteristic-2 predicate on an abelian group (`x + x = 0`). -/
class ExpTwo (V : Type u) [AbGroup V] where
  add_self : ∀ x : V, x + x = 0

section AbGroupLemmas
variable {A : Type u} [AbGroup A]

@[simp] theorem add_zero' (a : A) : a + 0 = a := AbGroup.add_zero a
@[simp] theorem zero_add' (a : A) : 0 + a = a := AbGroup.zero_add a
@[simp] theorem neg_add_cancel' (a : A) : (-a) + a = 0 := AbGroup.neg_add_cancel a

@[simp] theorem add_neg_cancel' (a : A) : a + (-a) = 0 := by
  rw [AbGroup.add_comm, AbGroup.neg_add_cancel]

@[simp] theorem sub_self' (a : A) : a - a = 0 := by
  rw [AbGroup.sub_eq_add_neg, add_neg_cancel']

@[simp] theorem neg_zero' : -(0 : A) = 0 := by
  have h := AbGroup.neg_add_cancel (0 : A)
  rw [AbGroup.add_zero] at h
  exact h

@[simp] theorem sub_zero' (a : A) : a - 0 = a := by
  rw [AbGroup.sub_eq_add_neg, neg_zero', AbGroup.add_zero]

@[simp] theorem zero_sub' (a : A) : 0 - a = -a := by
  rw [AbGroup.sub_eq_add_neg, AbGroup.zero_add]

theorem add_left_cancel' {a b c : A} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  rw [← AbGroup.add_assoc, ← AbGroup.add_assoc, AbGroup.neg_add_cancel,
      AbGroup.zero_add, AbGroup.zero_add] at h1
  exact h1

@[simp] theorem neg_neg' (a : A) : -(-a) = a := by
  apply add_left_cancel' (a := -a)
  rw [add_neg_cancel', AbGroup.neg_add_cancel]

theorem neg_add' (a b : A) : -(a + b) = (-a) + (-b) := by
  apply add_left_cancel' (a := a + b)
  rw [add_neg_cancel']
  symm
  calc
    (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by
      rw [AbGroup.add_assoc, ← AbGroup.add_assoc b (-a), AbGroup.add_comm b (-a),
          AbGroup.add_assoc (-a) b, ← AbGroup.add_assoc]
    _ = 0 + 0 := by rw [add_neg_cancel', add_neg_cancel']
    _ = 0 := AbGroup.add_zero 0

theorem sub_add_cancel' (a b : A) : (a - b) + b = a := by
  rw [AbGroup.sub_eq_add_neg, AbGroup.add_assoc, AbGroup.neg_add_cancel, AbGroup.add_zero]

theorem sub_eq_zero' {a b : A} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    rw [sub_add_cancel', AbGroup.zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self']

theorem add_add_add_comm' (a b c d : A) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [AbGroup.add_assoc, ← AbGroup.add_assoc b c d, AbGroup.add_comm b c,
      AbGroup.add_assoc c b d, ← AbGroup.add_assoc]

end AbGroupLemmas

section CRingLemmas
variable {R : Type u} [CRing R]

@[simp] theorem mul_zero' (a : R) : a * 0 = 0 := by
  apply add_left_cancel' (a := a * 0)
  rw [← CRing.left_distrib, AbGroup.add_zero, AbGroup.add_zero]

@[simp] theorem zero_mul' (a : R) : 0 * a = 0 := by
  rw [CRing.mul_comm, mul_zero']

end CRingLemmas

instance : AbGroup Int where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg

instance : CRing Int where
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Finite sum over a list in an abelian group. -/
def listSum {A : Type u} [AbGroup A] : List A → A
  | [] => 0
  | x :: xs => x + listSum xs

section ListSum
variable {A : Type u} [AbGroup A]

@[simp] theorem listSum_nil : listSum ([] : List A) = 0 := rfl
@[simp] theorem listSum_cons (x : A) (xs : List A) : listSum (x :: xs) = x + listSum xs := rfl

theorem listSum_append (l₁ l₂ : List A) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, AbGroup.add_assoc]

theorem listSum_map_add {α : Type v} (l : List α) (f g : α → A) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    exact add_add_add_comm' _ _ _ _

theorem listSum_map_zero {α : Type v} (l : List α) (f : α → A)
    (h : ∀ x ∈ l, f x = 0) : listSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_map_congr {α : Type v} (l : List α) (f g : α → A)
    (h : ∀ x ∈ l, f x = g x) : listSum (l.map f) = listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_swap {α : Type v} {β : Type w} (l₁ : List α) (l₂ : List β) (f : α → β → A) :
    listSum (l₁.map (fun a => listSum (l₂.map (fun b => f a b)))) =
    listSum (l₂.map (fun b => listSum (l₁.map (fun a => f a b)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, listSum_nil]
    symm
    exact listSum_map_zero l₂ _ (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [← listSum_map_add]

theorem listSum_map_mul_left {R : Type u} [CRing R] {α : Type v}
    (c : R) (l : List α) (f : α → R) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, CRing.left_distrib]

theorem listSum_map_mul_right {R : Type u} [CRing R] {α : Type v}
    (c : R) (l : List α) (f : α → R) :
    listSum (l.map (fun x => f x * c)) = listSum (l.map f) * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, CRing.right_distrib]

theorem listSum_map_const_int {α : Type v} (l : List α) (c : Int) :
    listSum (l.map (fun _ => c)) = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih, List.length_cons]
    have h1 : ((xs.length + 1 : Nat) : Int) * c = (xs.length : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    rw [h1, Int.add_comm]

theorem listSum_le_listSum {α : Type v} (l : List α) (f g : α → Int)
    (hle : ∀ x ∈ l, f x ≤ g x) :
    listSum (l.map f) ≤ listSum (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hle x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, listSum_cons]
    omega

theorem listSum_nonneg {α : Type v} (l : List α) (f : α → Int)
    (hge : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ listSum (l.map f) := by
  have h0 : listSum (l.map (fun _ => (0 : Int))) = 0 := listSum_map_zero l _ (fun _ _ => rfl)
  rw [← h0]
  exact listSum_le_listSum l _ f hge

end ListSum

/-- Helper: injective map preserves `List.Nodup`. -/
theorem nodup_map_inj {α : Type u} {β : Type v} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hx ((hf y x hfy) ▸ hy)

/-- Helper: removing one element from a `Nodup` list shifts `listSum` by that element. -/
theorem listSum_erase_int {α : Type u} [DecidableEq α] (f : α → Int) :
    ∀ (l : List α) (a : α), l.Nodup → a ∈ l →
      listSum (l.map f) = f a + listSum ((l.erase a).map f) := by
  intro l
  induction l with
  | nil => intro _ _ hmem; cases hmem
  | cons x xs ih =>
    intro a hnd hmem
    have ⟨_, hnd_xs⟩ := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head]
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      have ha_xs : a ∈ xs := by
        cases List.mem_cons.mp hmem with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false, List.map_cons, listSum_cons]
      rw [ih a hnd_xs ha_xs]
      omega

/-- Permuting a `Nodup` list preserves `listSum`. -/
theorem listSum_nodup_eq_of_mem_iff {α : Type u} [DecidableEq α] (f : α → Int) :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      listSum (l₁.map f) = listSum (l₂.map f) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hiff
    cases l₂ with
    | nil => rfl
    | cons y _ =>
      have : y ∈ ([] : List α) := (hiff y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    intro l₂ hnd₁ hnd₂ hiff
    have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd₁
    have hx_in₂ : x ∈ l₂ := (hiff x).mp (List.mem_cons_self ..)
    rw [listSum_erase_int f l₂ x hnd₂ hx_in₂]
    simp only [List.map_cons, listSum_cons]
    congr 1
    apply ih (l₂.erase x) hnd_xs (List.Nodup.erase x hnd₂)
    intro y
    constructor
    · intro hy_xs
      have hyx : y ≠ x := fun h => hx_not (h ▸ hy_xs)
      have hy_l₂ : y ∈ l₂ := (hiff y).mp (List.mem_cons_of_mem x hy_xs)
      exact (List.mem_erase_of_ne hyx).mpr hy_l₂
    · intro hy_er
      have hyx : y ≠ x := fun h => by
        have := (List.Nodup.mem_erase_iff hnd₂).mp hy_er
        exact this.1 h
      have hy_l₂ : y ∈ l₂ := List.mem_of_mem_erase hy_er
      have hy_cons := (hiff y).mpr hy_l₂
      cases List.mem_cons.mp hy_cons with
      | inl h => exact absurd h hyx
      | inr h => exact h

/-- Elementary integer square nonnegativity. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg x x]
    exact Int.mul_nonneg h' h'

/-- Elementary `2 a b ≤ a^2 + b^2` over `ℤ`. -/
theorem two_mul_le_sq_add_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  rw [hexp] at h
  omega

/-- **Exact Integer Cauchy–Schwarz Inequality**:
    For ANY finite list `l` and `a b : α → ℤ`,
    `(∑_{x ∈ l} a(x) b(x))² ≤ (∑_{x ∈ l} a(x)²) · (∑_{x ∈ l} b(x)²)`. -/
theorem cauchy_schwarz_int {α : Type u} (l : List α) (a b : α → Int) :
    let S_ab := listSum (l.map (fun x => a x * b x))
    let S_aa := listSum (l.map (fun x => a x * a x))
    let S_bb := listSum (l.map (fun x => b x * b x))
    S_ab * S_ab ≤ S_aa * S_bb := by
  dsimp only
  -- Proof via Lagrange's identity: ∑_{x,y} (a(x)b(y) - a(y)b(x))² = 2 (S_aa S_bb - S_ab²) ≥ 0!
  have hnonneg : 0 ≤ listSum (l.map (fun x => listSum (l.map (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))))) := by
    apply listSum_nonneg
    intro x _
    apply listSum_nonneg
    intro y _
    exact int_sq_nonneg _
  have hlagrange : listSum (l.map (fun x => listSum (l.map (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x)))))
    = 2 * (listSum (l.map (fun x => a x * a x)) * listSum (l.map (fun y => b y * b y))
           - listSum (l.map (fun x => a x * b x)) * listSum (l.map (fun y => a y * b y))) := by
    have hterm : ∀ x y : α,
        (a x * b y - a y * b x) * (a x * b y - a y * b x)
        = (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x)
          + (-2) * ((a x * b x) * (a y * b y)) := by
      intro x y
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h1 : (a x * b y) * (a x * b y) = (a x * a x) * (b y * b y) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (b y) (a x) (b y), Int.mul_comm (b y) (a x),
            Int.mul_assoc (a x) (b y) (b y), ← Int.mul_assoc]
      have h2 : (a y * b x) * (a y * b x) = (a y * a y) * (b x * b x) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (b x) (a y) (b x), Int.mul_comm (b x) (a y),
            Int.mul_assoc (a y) (b x) (b x), ← Int.mul_assoc]
      have h3 : (a x * b y) * (a y * b x) = (a x * b x) * (a y * b y) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (b y) (a y) (b x), Int.mul_comm (b y) (a y),
            Int.mul_assoc (a y) (b y) (b x), Int.mul_comm (b y) (b x),
            ← Int.mul_assoc (a y) (b x) (b y), Int.mul_comm (a y) (b x),
            Int.mul_assoc (b x) (a y) (b y), ← Int.mul_assoc]
      have h4 : (a y * b x) * (a x * b y) = (a x * b x) * (a y * b y) := by
        rw [Int.mul_comm (a y * b x) (a x * b y), h3]
      rw [h1, h2, h3, h4]
      omega
    have hcongr : listSum (l.map (fun x => listSum (l.map (fun y =>
        (a x * b y - a y * b x) * (a x * b y - a y * b x))))) =
      listSum (l.map (fun x => listSum (l.map (fun y =>
        (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x)
        + (-2) * ((a x * b x) * (a y * b y)))))) := by
      apply listSum_map_congr; intro x _; apply listSum_map_congr; intro y _; exact hterm x y
    rw [hcongr]
    -- Split the three sums
    have hsplit : ∀ x,
        listSum (l.map (fun y => (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x)
                                 + (-2) * ((a x * b x) * (a y * b y))))
        = (a x * a x) * listSum (l.map (fun y => b y * b y))
          + listSum (l.map (fun y => a y * a y)) * (b x * b x)
          + (-2) * ((a x * b x) * listSum (l.map (fun y => a y * b y))) := by
      intro x
      rw [listSum_map_add, listSum_map_add, listSum_map_mul_left, listSum_map_mul_right,
          listSum_map_mul_left, listSum_map_mul_left]
    rw [listSum_map_congr l _ _ (fun x _ => hsplit x),
        listSum_map_add, listSum_map_add,
        listSum_map_mul_right, listSum_map_mul_left,
        listSum_map_mul_left, listSum_map_mul_right]
    omega
  rw [hlagrange] at hnonneg
  omega

/-- Special case `b ≡ 1` (discrete Jensen for squares):
    `(∑_{x ∈ l} a(x))² ≤ |l| · ∑_{x ∈ l} a(x)²`. -/
theorem sq_sum_le_length_mul_sum_sq {α : Type u} (l : List α) (a : α → Int) :
    (listSum (l.map a)) * (listSum (l.map a)) ≤
      (l.length : Int) * listSum (l.map (fun x => a x * a x)) := by
  have hcs := cauchy_schwarz_int l a (fun _ => 1)
  have h1 : listSum (l.map (fun x => a x * 1)) = listSum (l.map a) := by
    apply listSum_map_congr; intro x _; exact Int.mul_one _
  have h2 : listSum (l.map (fun _ => (1 : Int) * 1)) = (l.length : Int) := by
    have := listSum_map_const_int l 1
    simpa using this
  dsimp only at hcs
  rw [h1, h2] at hcs
  rw [Int.mul_comm (l.length : Int)]
  exact hcs

end GowersMobius
