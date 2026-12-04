/-
  GowersMobius.SignPatternsAndGram
  Machine-checked formalization of Paper A, Corollary 1.5 (exact 2^k sign-pattern
  Walsh inversion), Lemma 5.1 (universal normalized Gram/Schur operator inequality),
  and the Section 6 sharp obstruction certificates.
-/
import GowersMobius.Algebra

namespace GowersMobius

/-! ### Part 1: Exact 2^k Sign-Pattern Indicator Identity (Corollary 1.5, Eq. (3.5)) -/

/-- Exact indicator product `∏_{i < k} (μ_i^2 + ε_i μ_i)` over a list of pairs `(μ_i, ε_i)`. -/
def signIndicatorProd : List (Int × Int) → Int
  | [] => 1
  | (m, e) :: rest => (m * m + e * m) * signIndicatorProd rest

/-- **Corollary 1.5 Exact Sign-Pattern Identity**:
    For ANY length `k`, ANY Möbius values `m_i ∈ {-1, 0, 1}`, and ANY sign pattern `e_i ∈ {-1, 1}`:
    `∏_{i=1}^k (m_i² + e_i m_i) = if (∀ i, m_i = e_i) then 2^k else 0`! -/
theorem signIndicatorProd_exact (pairs : List (Int × Int))
    (hm : ∀ p ∈ pairs, p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1)
    (he : ∀ p ∈ pairs, p.2 = -1 ∨ p.2 = 1) :
    signIndicatorProd pairs =
      if (∀ p ∈ pairs, p.1 = p.2) then (2 : Int) ^ pairs.length else 0 := by
  induction pairs with
  | nil => simp [signIndicatorProd]
  | cons p rest ih =>
    have hp1 := hm p (List.mem_cons_self ..)
    have hp2 := he p (List.mem_cons_self ..)
    have hih := ih (fun q hq => hm q (List.mem_cons_of_mem p hq))
                   (fun q hq => he q (List.mem_cons_of_mem p hq))
    simp only [signIndicatorProd, hih, List.length_cons]
    have hfactor : p.1 * p.1 + p.2 * p.1 = if p.1 = p.2 then 2 else 0 := by
      rcases hp1 with h1 | h1 | h1 <;> rcases hp2 with h2 | h2 <;> simp [h1, h2]
    rw [hfactor]
    by_cases hp_eq : p.1 = p.2
    · by_cases hrest : ∀ q ∈ rest, q.1 = q.2
      · have hall : ∀ q ∈ p :: rest, q.1 = q.2 := by
          intro q hq
          cases List.mem_cons.mp hq with
          | inl hqp => subst hqp; exact hp_eq
          | inr hqr => exact hrest q hqr
        simp only [hp_eq, ite_true]
        rw [ite_eq_left_iff.mpr (fun h => absurd hrest h),
            ite_eq_left_iff.mpr (fun h => absurd hall h), Int.pow_succ, Int.mul_comm]
      · have hnot : ¬ (∀ q ∈ p :: rest, q.1 = q.2) := fun hall =>
          hrest (fun q hq => hall q (List.mem_cons_of_mem p hq))
        simp only [hp_eq, ite_true]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hrest),
            ite_eq_right_iff.mpr (fun h => absurd h hnot), Int.mul_zero]
    · have hnot : ¬ (∀ q ∈ p :: rest, q.1 = q.2) := fun hall =>
        hp_eq (hall p (List.mem_cons_self ..))
      simp only [hp_eq, ite_false]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Int.zero_mul]

/-! ### Part 2: Universal Normalized Gram / Schur Operator Inequality (Lemma 5.1) -/

/-- Unnormalized inner product `⟨f, g⟩ := ∑_{x ∈ dom} f(x) g(x)` over `ℤ`. -/
def innerProd {α : Type u} (dom : List α) (f g : α → Int) : Int :=
  listSum (dom.map (fun x => f x * g x))

/-- **Theorem (Paper A, Lemma 5.1 — Universal Gram / Schur Operator Inequality)**:
    Let `dom` be any finite domain, `idxs` any `Nodup` list of shift indices of size `J`,
    and `u : ι → α → ℤ` vectors satisfying:
    - diagonal norm bound: `⟨u_h, u_h⟩ ≤ D` for all `h ∈ idxs`,
    - off-diagonal correlation bound: `|⟨u_h, u_{h'}⟩| ≤ B` for all distinct `h ≠ h'` in `idxs`
      (with `0 ≤ B`).
    Then for **EVERY** weight `w : α → ℤ`:
    `∑_{h ∈ idxs} ⟨w, u_h⟩² ≤ (D + (J - 1) · B) · ⟨w, w⟩`!
    (Dividing by `J · |dom|²` gives `(1/J) ∑_h |⟨w, u_h⟩|² ≤ (1/J + b) ‖w‖₂²`.) -/
theorem gram_schur_inequality {α : Type u} {ι : Type v} [DecidableEq ι]
    (dom : List α) (idxs : List ι) (hnd : idxs.Nodup) (hne : idxs ≠ [])
    (u : ι → α → Int) (w : α → Int) (D B : Int)
    (hB : 0 ≤ B)
    (hdiag : ∀ h ∈ idxs, innerProd dom (u h) (u h) ≤ D)
    (hoff : ∀ h ∈ idxs, ∀ h' ∈ idxs, h ≠ h' →
      -B ≤ innerProd dom (u h) (u h') ∧ innerProd dom (u h) (u h') ≤ B) :
    let S := listSum (idxs.map (fun h => innerProd dom w (u h) * innerProd dom w (u h)))
    S ≤ (D + ((idxs.length : Int) - 1) * B) * innerProd dom w w := by
  dsimp only
  let c : ι → Int := fun h => innerProd dom w (u h)
  let S : Int := listSum (idxs.map (fun h => c h * c h))
  let v : α → Int := fun x => listSum (idxs.map (fun h => c h * u h x))
  have hS_nonneg : 0 ≤ S := listSum_nonneg idxs _ (fun h _ => int_sq_nonneg (c h))
  -- Step 1: S = ⟨w, v⟩, so by Cauchy-Schwarz, S² ≤ ⟨w, w⟩ · ⟨v, v⟩!
  have hS_eq : S = innerProd dom w v := by
    unfold innerProd
    simp only [S, c, v]
    have h1 : listSum (dom.map (fun x => w x * listSum (idxs.map (fun h => innerProd dom w (u h) * u h x)))) =
        listSum (dom.map (fun x => listSum (idxs.map (fun h => innerProd dom w (u h) * (w x * u h x))))) := by
      apply listSum_map_congr; intro x _
      rw [← listSum_map_mul_left]
      apply listSum_map_congr; intro h _
      rw [Int.mul_comm (w x), Int.mul_assoc, Int.mul_comm (u h x)]
    rw [h1, listSum_swap (l₁ := dom)]
    apply listSum_map_congr; intro h _
    rw [listSum_map_mul_left]
    rfl
  have hcs : S * S ≤ innerProd dom w w * innerProd dom v v := by
    rw [hS_eq]
    exact cauchy_schwarz_int dom w v
  -- Step 2: Expand ⟨v, v⟩ = ∑_{h, h'} c(h) c(h') ⟨u_h, u_{h'}⟩ ≤ (D + (J - 1) B) · S!
  have hvv_exp : innerProd dom v v =
      listSum (idxs.map (fun h => listSum (idxs.map (fun h' =>
        c h * c h' * innerProd dom (u h) (u h'))))) := by
    unfold innerProd
    simp only [v]
    have h1 : listSum (dom.map (fun x =>
          listSum (idxs.map (fun h => c h * u h x)) * listSum (idxs.map (fun h' => c h' * u h' x)))) =
        listSum (dom.map (fun x =>
          listSum (idxs.map (fun h =>
            listSum (idxs.map (fun h' => (c h * c h') * (u h x * u h' x))))))) := by
      apply listSum_map_congr; intro x _
      rw [← listSum_map_mul_right]
      apply listSum_map_congr; intro h _
      rw [← listSum_map_mul_left]
      apply listSum_map_congr; intro h' _
      rw [Int.mul_assoc, ← Int.mul_assoc (u h x) (c h') (u h' x), Int.mul_comm (u h x) (c h'),
          Int.mul_assoc (c h') (u h x) (u h' x), ← Int.mul_assoc]
    rw [h1, listSum_swap (l₁ := dom)]
    apply listSum_map_congr; intro h _
    rw [listSum_swap (l₁ := dom)]
    apply listSum_map_congr; intro h' _
    rw [listSum_map_mul_left]
  -- Bound 2 * ⟨v, v⟩ ≤ 2 * (D + (J - 1) B) * S using 2 * c(h) * c(h') * G_{h,h'} ≤ B * (c(h)² + c(h')²)!
  have h2vv : 2 * innerProd dom v v ≤ 2 * ((D + ((idxs.length : Int) - 1) * B) * S) := by
    rw [hvv_exp, ← listSum_map_mul_left]
    have hterm_le : ∀ h ∈ idxs,
        2 * listSum (idxs.map (fun h' => c h * c h' * innerProd dom (u h) (u h')))
        ≤ listSum (idxs.map (fun h' =>
            if h = h' then 2 * (D * (c h * c h))
            else B * (c h * c h + c h' * c h'))) := by
      intro h hh
      rw [← listSum_map_mul_left]
      apply listSum_le_listSum
      intro h' hh'
      by_cases heq : h = h'
      · subst heq
        simp only [ite_true]
        have hd := hdiag h hh
        have hsq := int_sq_nonneg (c h)
        have hm := Int.mul_le_mul_of_nonneg_left hd hsq
        have hcomm : c h * c h * innerProd dom (u h) (u h) ≤ D * (c h * c h) := by
          rw [Int.mul_comm D]; exact hm
        omega
      · simp only [heq, ite_false]
        have ⟨hlo, hhi⟩ := hoff h hh h' hh' heq
        let g := innerProd dom (u h) (u h')
        change 2 * (c h * c h' * g) ≤ B * (c h * c h + c h' * c h')
        -- Goal: 2 * (c h * c h' * g) ≤ B * (c h * c h + c h' * c h')
        -- Since -B ≤ g ≤ B, |c h * c h' * g| ≤ B * |c h * c h'|, and 2 * |c h * c h'| ≤ c h² + c h'²!
        have hpm : ∀ x y : Int, 2 * (x * y) ≤ x * x + y * y ∧ -(2 * (x * y)) ≤ x * x + y * y := by
          intro x y
          refine ⟨two_mul_le_sq_add_sq x y, ?_⟩
          have h := two_mul_le_sq_add_sq (-x) y
          rw [Int.neg_mul_neg, Int.neg_mul] at h
          omega
        have ⟨hpos, hneg⟩ := hpm (c h) (c h')
        by_cases hprod : 0 ≤ c h * c h'
        · have h1 : (c h * c h') * g ≤ (c h * c h') * B :=
            Int.mul_le_mul_of_nonneg_left hhi hprod
          have h2 : 2 * ((c h * c h') * B) ≤ B * (c h * c h + c h' * c h') := by
            have h3 := Int.mul_le_mul_of_nonneg_left hpos hB
            have h4 : B * (2 * (c h * c h')) = 2 * (c h * c h' * B) := by
              rw [Int.mul_comm B, Int.mul_assoc, Int.mul_comm (c h * c h') B, ← Int.mul_assoc]
            omega
          omega
        · have hprod' : 0 ≤ -(c h * c h') := by omega
          have h1 : (-(c h * c h')) * (-g) ≤ (-(c h * c h')) * B :=
            Int.mul_le_mul_of_nonneg_left (by omega) hprod'
          have heq1 : (-(c h * c h')) * (-g) = (c h * c h') * g := Int.neg_mul_neg _ _
          rw [heq1] at h1
          have h2 : 2 * ((-(c h * c h')) * B) ≤ B * (c h * c h + c h' * c h') := by
            have h3 := Int.mul_le_mul_of_nonneg_left hneg hB
            have h4 : B * (-(2 * (c h * c h'))) = 2 * ((-(c h * c h')) * B) := by
              rw [Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.mul_comm B (2 * (c h * c h')),
                  Int.mul_assoc 2 (c h * c h') B]
            omega
          omega
    have hsum1 := listSum_le_listSum idxs _ _ hterm_le
    -- Evaluate the RHS double sum explicitly!
    have hrhs_eval : listSum (idxs.map (fun h =>
        listSum (idxs.map (fun h' =>
          if h = h' then 2 * (D * (c h * c h))
          else B * (c h * c h + c h' * c h'))))) =
        2 * ((D + ((idxs.length : Int) - 1) * B) * S) := by
      -- For each fixed h ∈ idxs, split the inner sum at h' = h using `listSum_erase_int`!
      have hinner : ∀ h ∈ idxs,
          listSum (idxs.map (fun h' =>
            if h = h' then 2 * (D * (c h * c h))
            else B * (c h * c h + c h' * c h')))
          = 2 * (D * (c h * c h)) + ((idxs.length : Int) - 1) * (B * (c h * c h))
            + B * (S - c h * c h) := by
        intro h hh
        rw [listSum_erase_int _ idxs h hnd hh]
        simp only [ite_true]
        have hnot_h : ∀ h' ∈ idxs.erase h, h ≠ h' := by
          intro h' hh' heq
          subst heq
          exact (List.Nodup.mem_erase_iff hnd).mp hh' |>.1 rfl
        have hcongr : listSum ((idxs.erase h).map (fun h' =>
              if h = h' then 2 * (D * (c h * c h)) else B * (c h * c h + c h' * c h'))) =
            listSum ((idxs.erase h).map (fun h' => B * (c h * c h) + B * (c h' * c h'))) := by
          apply listSum_map_congr
          intro h' hh'
          simp only [hnot_h h' hh', ite_false, Int.mul_add]
        rw [hcongr, listSum_map_add, listSum_map_const_int, listSum_map_mul_left]
        have hlen_er : ((idxs.erase h).length : Int) = (idxs.length : Int) - 1 := by
          have := List.length_erase_of_mem hh
          have hpos : 1 ≤ idxs.length := by
            cases idxs with
            | nil => cases hh
            | cons _ _ => simp
          omega
        have hS_er : listSum ((idxs.erase h).map (fun h' => c h' * c h')) = S - c h * c h := by
          have := listSum_erase_int (fun h' => c h' * c h') idxs h hnd hh
          change S = c h * c h + listSum ((idxs.erase h).map (fun h' => c h' * c h')) at this
          omega
        rw [hlen_er, hS_er]
        omega
      rw [listSum_map_congr idxs _ _ hinner]
      -- Sum over h ∈ idxs:
      have hrewrite : ∀ h : ι,
          2 * (D * (c h * c h)) + ((idxs.length : Int) - 1) * (B * (c h * c h)) + B * (S - c h * c h)
          = (2 * D + ((idxs.length : Int) - 2) * B) * (c h * c h) + B * S := by
        intro h
        rw [Int.mul_sub, Int.add_mul, Int.mul_assoc 2 D, Int.sub_mul, Int.sub_mul,
            Int.one_mul, Int.sub_mul, Int.mul_assoc ((idxs.length : Int)) B (c h * c h),
            Int.mul_assoc 2 B (c h * c h)]
        omega
      rw [listSum_map_congr idxs _ _ (fun h _ => hrewrite h),
          listSum_map_add, listSum_map_mul_left, listSum_map_const_int]
      change (2 * D + ((idxs.length : Int) - 2) * B) * S + (idxs.length : Int) * (B * S) = _
      rw [Int.add_mul, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.one_mul,
          Int.mul_assoc 2 D S, Int.mul_assoc (idxs.length : Int) B S,
          Int.mul_assoc 2 B S, Int.mul_add, Int.mul_sub]
      omega
    rw [hrhs_eval] at hsum1
    exact hsum1
  have hvv : innerProd dom v v ≤ (D + ((idxs.length : Int) - 1) * B) * S := by omega
  change S ≤ (D + ((idxs.length : Int) - 1) * B) * innerProd dom w w
  by_cases hS0 : S = 0
  · cases idxs with
    | nil => exact absurd rfl hne
    | cons h₀ rest =>
      have hD0 : 0 ≤ D := Int.le_trans
        (listSum_nonneg dom _ (fun x _ => int_sq_nonneg (u h₀ x)))
        (hdiag h₀ (List.mem_cons_self ..))
      have hw0 : 0 ≤ innerProd dom w w := listSum_nonneg dom _ (fun x _ => int_sq_nonneg _)
      have hJ1 : 0 ≤ (((h₀ :: rest).length : Int) - 1) := by simp
      have hcoeff : 0 ≤ D + (((h₀ :: rest).length : Int) - 1) * B := by
        have := Int.mul_nonneg hJ1 hB
        omega
      rw [hS0]
      exact Int.mul_nonneg hcoeff hw0
  · have hS_pos : 0 < S := by omega
    have hw0 : 0 ≤ innerProd dom w w := listSum_nonneg dom _ (fun x _ => int_sq_nonneg _)
    have hmul := Int.mul_le_mul_of_nonneg_left hvv hw0
    have htrans := Int.le_trans hcs hmul
    have hcomm : innerProd dom w w * ((D + ((idxs.length : Int) - 1) * B) * S) =
        ((D + ((idxs.length : Int) - 1) * B) * innerProd dom w w) * S := by
      rw [← Int.mul_assoc, Int.mul_comm (innerProd dom w w)]
    rw [hcomm] at htrans
    exact Int.le_of_mul_le_mul_right htrans hS_pos

/-- **Section 6, Obstruction (O1)**: The four paired Möbius signs `(-1, -1, -1, +1)`
    on the `L = 8, B = T` plane have product `-1 ≠ 1`, ruling out an affine phase. -/
theorem bw_linearity_obstruction_product :
    ((-1 : Int) * (-1) * (-1) * 1 = -1) ∧ ((-1 : Int) * (-1) * (-1) * 1 ≠ 1) := by
  decide

end GowersMobius
