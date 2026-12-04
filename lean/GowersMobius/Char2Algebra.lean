/-
  GowersMobius.Char2Algebra
  Machine-checked formalization of Paper A, Section 2 & Lemma 3.1:
  - Characteristic-2 Frobenius additivity `(a + b)^2 = a^2 + b^2` on polynomials
    (proving the square subgroup `H_b = {R^2}` is an additive subgroup),
  - Exact even/odd splitting `G(T) = E(T^2) + T V(T^2)`, derivative identity `G'(T) = V(T^2)`,
    and square-shift invariance of the derivative `V`,
  - Exact modulo-π² square-class collapse `(R + π W)^2 = R^2 + π^2 W^2` (Corollary 1.5 positivity),
  - Universal k-point common-kernel gcd reduction (Lemma 3.1).
-/
import GowersMobius.Algebra

namespace GowersMobius

/-- Formal polynomial operations over a commutative ring `R` represented by `ℕ → R`. -/
def polyAdd {R : Type u} [CRing R] (f g : Nat → R) : Nat → R :=
  fun n => f n + g n

def polyMul {R : Type u} [CRing R] (f g : Nat → R) : Nat → R :=
  fun n => listSum ((List.range (n + 1)).map (fun i => f i * g (n - i)))

/-- Even/odd splitting `E(k) = G(2k)`, `V(k) = G(2k + 1)` and recombination `E(T^2) + T V(T^2)`. -/
def evenPart {R : Type u} (G : Nat → R) : Nat → R := fun k => G (2 * k)
def oddPart {R : Type u} (G : Nat → R) : Nat → R := fun k => G (2 * k + 1)

def recombine {R : Type u} (E V : Nat → R) : Nat → R :=
  fun n => if n % 2 = 0 then E (n / 2) else V (n / 2)

/-- Formal derivative in characteristic 2: `(G')_n = G_{n+1}` if `n` is even, and `0` if `n` is odd. -/
def derivChar2 {R : Type u} [CRing R] (G : Nat → R) : Nat → R :=
  fun n => if n % 2 = 0 then G (n + 1) else 0

/-- Polynomial squaring in characteristic 2 (Frobenius): `(R^2)_{2k} = R_k^2`, `(R^2)_{2k+1} = 0`. -/
def polyFrobSq {R : Type u} [CRing R] (P : Nat → R) : Nat → R :=
  fun n => if n % 2 = 0 then P (n / 2) * P (n / 2) else 0

section Char2Polynomials
variable {R : Type u}

/-- **Exact Even/Odd Splitting**: every `G : ℕ → R` equals `E(T^2) + T V(T^2)` coefficient-wise. -/
theorem recombine_even_odd (G : Nat → R) (n : Nat) :
    recombine (evenPart G) (oddPart G) n = G n := by
  unfold recombine evenPart oddPart
  by_cases h : n % 2 = 0
  · simp only [h, ite_true]
    congr 1; omega
  · simp only [h, ite_false]
    congr 1; omega

/-- **Characteristic-2 Derivative Identity**: `G'(T) = V(T^2)` (where `V = oddPart G`). -/
theorem derivChar2_eq_oddPart_sq [CRing R] (G : Nat → R) (n : Nat) :
    derivChar2 G n = recombine (oddPart G) (fun _ => 0) n := by
  unfold derivChar2 recombine oddPart
  by_cases h : n % 2 = 0
  · simp only [h, ite_true]
    congr 1; omega
  · simp only [h, ite_false]

/-- **Frobenius Additivity in Characteristic 2**: `(a + b)^2 = a^2 + b^2` for all `a, b ∈ R`. -/
theorem frob_sq_add [CRing R] [ExpTwo R] (a b : R) :
    (a + b) * (a + b) = a * a + b * b := by
  rw [CRing.right_distrib, CRing.left_distrib, CRing.left_distrib, CRing.mul_comm b a]
  rw [AbGroup.add_assoc (a * a) (a * b) (a * b + b * b),
      ← AbGroup.add_assoc (a * b) (a * b) (b * b),
      ExpTwo.add_self (a * b), AbGroup.zero_add]

/-- **Polynomial Square Additivity**: `(P + Q)^2 = P^2 + Q^2` coefficient-wise, proving that
    `H_b = {R^2 : deg R < b}` is an additive subgroup of `R[T]_{<N}`! -/
theorem polyFrobSq_add [CRing R] [ExpTwo R] (P Q : Nat → R) (n : Nat) :
    polyFrobSq (polyAdd P Q) n = polyAdd (polyFrobSq P) (polyFrobSq Q) n := by
  unfold polyFrobSq polyAdd
  by_cases h : n % 2 = 0
  · simp only [h, ite_true]
    exact frob_sq_add (P (n / 2)) (Q (n / 2))
  · simp only [h, ite_false, AbGroup.add_zero]

/-- **Cauchy-Product Squaring equals Frobenius Squaring in Characteristic 2**:
    `polyMul P P n = polyFrobSq P n` for EVERY `P : ℕ → R` and EVERY `n : ℕ`! -/
theorem polyMul_self_eq_polyFrobSq [CRing R] [ExpTwo R] (P : Nat → R) (n : Nat) :
    polyMul P P n = polyFrobSq P n := by
  unfold polyMul polyFrobSq
  have hpair : ∀ (a b : Nat) (g : Nat → R),
      (∀ i, i ≤ a + b → g i = g (a + b - i)) →
      (a ≤ b) →
      listSum ((List.range (b - a + 1)).map (fun k => g (a + k))) =
        if (a + b) % 2 = 0 then g ((a + b) / 2) else 0 := by
    intro a b
    suffices hstrong : ∀ (d : Nat) (a : Nat) (g : Nat → R),
        (∀ i, a ≤ i → i ≤ a + d → g i = g (2 * a + d - i)) →
        listSum ((List.range (d + 1)).map (fun k => g (a + k))) =
          if d % 2 = 0 then g (a + d / 2) else 0 by
      intro g hsym hab
      have hd := hstrong (b - a) a g (fun i h1 h2 => by
        have h1' : i ≤ a + b := by omega
        have h2' : 2 * a + (b - a) - i = a + b - i := by omega
        rw [h2']; exact hsym i h1')
      rw [hd]
      have hpar : ((b - a) % 2 = 0) ↔ ((a + b) % 2 = 0) := by omega
      by_cases h : (b - a) % 2 = 0
      · have h' : (a + b) % 2 = 0 := hpar.mp h
        simp only [h, h', ite_true]
        congr 1; omega
      · have h' : ¬ ((a + b) % 2 = 0) := fun hc => h (hpar.mpr hc)
        simp only [h, h', ite_false]
    intro d
    refine Nat.strongRecOn d ?_
    intro d ih a g hsym
    match d with
    | 0 =>
      simp [listSum]
    | 1 =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
                 List.map_singleton, listSum_append, listSum_cons, listSum_nil, AbGroup.add_zero]
      have heq : g (a + 0) = g (a + 1) := by
        have := hsym a (by omega) (by omega)
        have h1 : 2 * a + 1 - a = a + 1 := by omega
        rw [h1] at this
        simpa using this
      rw [heq, ExpTwo.add_self]
      rfl
    | d' + 2 =>
      have hsplit : List.range (d' + 3) =
          0 :: ((List.range (d' + 1)).map (fun k => k + 1) ++ [d' + 2]) := by
        rw [List.range_succ, List.range_succ_eq_map, List.cons_append]
      rw [hsplit, List.map_cons, listSum_cons, List.map_append, listSum_append,
          List.map_singleton, listSum_cons, listSum_nil, AbGroup.add_zero, List.map_map]
      have hend : g (a + 0) = g (a + (d' + 2)) := by
        have := hsym a (by omega) (by omega)
        have h1 : 2 * a + (d' + 2) - a = a + (d' + 2) := by omega
        rw [h1] at this
        simpa using this
      rw [← hend, AbGroup.add_comm (listSum _) (g (a + 0)), ← AbGroup.add_assoc,
          ExpTwo.add_self, AbGroup.zero_add]
      have hmid : listSum ((List.range (d' + 1)).map ((fun k => g (a + k)) ∘ (fun k => k + 1))) =
          listSum ((List.range (d' + 1)).map (fun k => g ((a + 1) + k))) := by
        apply listSum_map_congr
        intro k _; simp only [Function.comp_apply]; congr 1; omega
      rw [hmid, ih d' (by omega) (a + 1) g (fun i h1 h2 => by
        have h1' : a ≤ i := by omega
        have h2' : i ≤ a + (d' + 2) := by omega
        have h3' : 2 * (a + 1) + d' - i = 2 * a + (d' + 2) - i := by omega
        rw [h3']; exact hsym i h1' h2')]
      have hpar : (d' % 2 = 0) ↔ ((d' + 2) % 2 = 0) := by omega
      by_cases h : d' % 2 = 0
      · have h' : (d' + 2) % 2 = 0 := hpar.mp h
        simp only [h, h', ite_true]
        congr 1; omega
      · have h' : ¬ ((d' + 2) % 2 = 0) := fun hc => h (hpar.mpr hc)
        simp only [h, h', ite_false]
  have hres := hpair 0 n (fun i => P i * P (n - i))
    (fun i hi => by
      have hsub : n - (0 + n - i) = i := by omega
      have h0n : 0 + n - i = n - i := by omega
      rw [hsub, h0n, CRing.mul_comm])
    (Nat.zero_le n)
  simp only [Nat.sub_zero, Nat.zero_add] at hres
  rw [hres]
  by_cases h : n % 2 = 0
  · simp only [h, ite_true]
    have hhalf : n - n / 2 = n / 2 := by omega
    rw [hhalf]
  · simp only [h, ite_false]

/-- **Exact Square-Shift Invariance of the Derivative `V`**:
    Shifting `G` by ANY square `R^2` leaves `oddPart(G + R^2) = oddPart(G)` identically! -/
theorem oddPart_add_square [CRing R] (G P : Nat → R) (k : Nat) :
    oddPart (polyAdd G (polyFrobSq P)) k = oddPart G k := by
  unfold oddPart polyAdd polyFrobSq
  simp

/-- **Exact Modulo-π² Square-Class Collapse (Corollary 1.5 Local Positivity)**:
    In ANY commutative ring of characteristic 2, `(R + π · W)² = R² + π² · W²`.
    Hence squares modulo `π²` depend ONLY on `R mod π`, so `# {h₀ + S R_i² mod π²} ≤ |π| < |π|²`! -/
theorem char2_square_mod_pi_sq [CRing R] [ExpTwo R] (r π w : R) :
    (r + π * w) * (r + π * w) = r * r + (π * π) * (w * w) := by
  rw [frob_sq_add]
  congr 1
  rw [CRing.mul_assoc, ← CRing.mul_assoc w π w, CRing.mul_comm w π,
      CRing.mul_assoc π w w, ← CRing.mul_assoc]

end Char2Polynomials

/-! ### Universal k-Point Common-Kernel GCD Reduction (Paper A, Lemma 3.1) -/

/-- **Lemma 3.1 (Exact k-Point Common-Kernel GCD Reduction — Universal)**:
    For ANY commutative ring/monoid with a multiplicative Möbius function `μ` (valued in `ℤ`
    satisfying `μ(a · b) = if coprime a b then μ a * μ b else 0`), ANY squarefree `S = d · U`
    (so `coprime d U` and `μ U * μ U = 1`), and ANY `F = d · F₁` with `coprime F₁ U`:
    setting `Y = U · F₁`, for EVERY shift `R_i`,
    `μ(F + S · R_i²) = (if coprime d (F₁ + U · R_i²) then 1 else 0) * μ d * μ U * μ(Y + (U · R_i)²)`. -/
theorem common_kernel_gcd_reduction
    {M : Type u} [CRing M]
    (coprime : M → M → Prop) [∀ a b, Decidable (coprime a b)]
    (μ : M → Int)
    (hmult : ∀ a b : M, μ (a * b) = if coprime a b then μ a * μ b else 0)
    (hcop_add_mul : ∀ u a b : M, coprime u a → coprime u (a + u * b))
    {S d U F F₁ R : M}
    (hS : S = d * U)
    (hF : F = d * F₁)
    (hF1U : coprime U F₁)
    (hUsqf : μ U * μ U = 1) :
    let Y := U * F₁
    μ (F + S * (R * R)) =
      (if coprime d (F₁ + U * (R * R)) then 1 else 0) * μ d * μ U *
      μ (Y + (U * R) * (U * R)) := by
  dsimp only
  have hfac1 : F + S * (R * R) = d * (F₁ + U * (R * R)) := by
    rw [hF, hS, CRing.left_distrib, CRing.mul_assoc]
  have hfac2 : U * (F₁ + U * (R * R)) = U * F₁ + (U * R) * (U * R) := by
    rw [CRing.left_distrib]
    congr 1
    rw [CRing.mul_assoc U R (U * R), ← CRing.mul_assoc R U R, CRing.mul_comm R U,
        CRing.mul_assoc U R R, ← CRing.mul_assoc]
  have hcopU : coprime U (F₁ + U * (R * R)) := hcop_add_mul U F₁ (R * R) hF1U
  have hμY : μ (U * F₁ + (U * R) * (U * R)) = μ U * μ (F₁ + U * (R * R)) := by
    rw [← hfac2, hmult U (F₁ + U * (R * R))]
    simp [hcopU]
  rw [hfac1, hmult d (F₁ + U * (R * R)), hμY]
  by_cases hcopD : coprime d (F₁ + U * (R * R))
  · simp only [hcopD, ite_true, Int.one_mul]
    -- Need: μ d * μ (F₁ + U * (R * R)) = μ d * μ U * (μ U * μ (F₁ + U * (R * R)))
    rw [Int.mul_assoc (μ d) (μ U) (μ U * μ (F₁ + U * (R * R))),
        ← Int.mul_assoc (μ U) (μ U) (μ (F₁ + U * (R * R))),
        hUsqf, Int.one_mul]
  · simp [hcopD]

end GowersMobius
