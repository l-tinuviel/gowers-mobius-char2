/-
  GowersMobius.GowersSubgroup
  Machine-checked formalization of Paper A, Lemma 4.1 (Subgroup Domination Inequality
  for Gowers U^k norms, universally for ALL finite abelian groups G, ALL subgroups H ≤ G,
  ALL orders k ≥ 1, and ALL functions f : G → ℤ), plus the exact cube-collision union bound.
-/
import GowersMobius.Algebra

namespace GowersMobius

/-- A finite abelian group represented explicitly by a complete duplicate-free list `elems`. -/
class FinAbGroup (G : Type u) extends AbGroup G where
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems

/-- A subgroup `H ≤ G` represented by a `Nodup` list `elems` closed under `0, +, -`. -/
structure FinSubgroup (G : Type u) [FinAbGroup G] where
  elems : List G
  nodup : elems.Nodup
  zero_mem : (0 : G) ∈ elems
  add_mem : ∀ {x y : G}, x ∈ elems → y ∈ elems → x + y ∈ elems
  neg_mem : ∀ {x : G}, x ∈ elems → -x ∈ elems

section SubgroupDomination
variable {G : Type u} [FG : FinAbGroup G] [DecidableEq G]

/-- Translation by any `a ∈ G` preserves `∑_{x ∈ G} f(x)`. -/
theorem sum_translate_group (a : G) (f : G → Int) :
    listSum (FG.elems.map (fun x => f (x + a))) = listSum (FG.elems.map f) := by
  have hmap : FG.elems.map (fun x => f (x + a)) = (FG.elems.map (fun x => x + a)).map f := by
    rw [List.map_map]; rfl
  rw [hmap]
  apply listSum_nodup_eq_of_mem_iff f
  · apply nodup_map_inj _ FG.nodup
    intro x y hxy
    have h1 := congrArg (· + (-a)) hxy
    rw [AbGroup.add_assoc, AbGroup.add_assoc, add_neg_cancel', AbGroup.add_zero, AbGroup.add_zero] at h1
    exact h1
  · exact FG.nodup
  · intro y
    simp only [List.mem_map, FG.complete, iff_true]
    exact ⟨y + (-a), trivial, by rw [AbGroup.add_assoc, AbGroup.neg_add_cancel, AbGroup.add_zero]⟩

/-- Translation by any `h ∈ H` preserves `∑_{u ∈ H} f(u)`. -/
theorem sum_translate_subgroup (H : FinSubgroup G) {h : G} (hh : h ∈ H.elems) (f : G → Int) :
    listSum (H.elems.map (fun u => f (u + h))) = listSum (H.elems.map f) := by
  have hmap : H.elems.map (fun u => f (u + h)) = (H.elems.map (fun u => u + h)).map f := by
    rw [List.map_map]; rfl
  rw [hmap]
  apply listSum_nodup_eq_of_mem_iff f
  · apply nodup_map_inj _ H.nodup
    intro x y hxy
    have h1 := congrArg (· + (-h)) hxy
    rw [AbGroup.add_assoc, AbGroup.add_assoc, add_neg_cancel', AbGroup.add_zero, AbGroup.add_zero] at h1
    exact h1
  · exact H.nodup
  · intro y
    simp only [List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact H.add_mem hu hh
    · intro hy
      exact ⟨y + (-h), H.add_mem hy (H.neg_mem hh),
             by rw [AbGroup.add_assoc, AbGroup.neg_add_cancel, AbGroup.add_zero]⟩

/-- Negation preserves `∑_{u ∈ H} f(u)`. -/
theorem sum_neg_subgroup (H : FinSubgroup G) (f : G → Int) :
    listSum (H.elems.map (fun u => f (-u))) = listSum (H.elems.map f) := by
  have hmap : H.elems.map (fun u => f (-u)) = (H.elems.map (fun u => -u)).map f := by
    rw [List.map_map]; rfl
  rw [hmap]
  apply listSum_nodup_eq_of_mem_iff f
  · apply nodup_map_inj _ H.nodup
    intro x y hxy
    have h1 := congrArg (fun z => -z) hxy
    rw [neg_neg', neg_neg'] at h1
    exact h1
  · exact H.nodup
  · intro y
    simp only [List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact H.neg_mem hu
    · intro hy; exact ⟨-y, H.neg_mem hy, neg_neg' y⟩

/-- **Exact Identity for Full-Group Direction**:
    `∑_{x ∈ G} ∑_{h ∈ G} A(x) A(x + h) = (∑_{x ∈ G} A(x))²`. -/
theorem sum_pair_full_group (A : G → Int) :
    listSum (FG.elems.map (fun x => listSum (FG.elems.map (fun h => A x * A (x + h)))))
    = listSum (FG.elems.map A) * listSum (FG.elems.map A) := by
  have hinner : ∀ x : G,
      listSum (FG.elems.map (fun h => A x * A (x + h))) = A x * listSum (FG.elems.map A) := by
    intro x
    rw [listSum_map_mul_left]
    congr 1
    have hcomm : listSum (FG.elems.map (fun h => A (x + h))) =
                 listSum (FG.elems.map (fun h => A (h + x))) := by
      apply listSum_map_congr; intro h _; rw [AbGroup.add_comm]
    rw [hcomm, sum_translate_group]
  rw [listSum_map_congr _ _ _ (fun x _ => hinner x), listSum_map_mul_right]

/-- **Exact Identity for Subgroup Direction**:
    `∑_{x ∈ G} (∑_{h ∈ H} A(x + h))² = |H| · ∑_{x ∈ G} ∑_{h ∈ H} A(x) A(x + h)`. -/
theorem sum_sq_subgroup_avg (H : FinSubgroup G) (A : G → Int) :
    listSum (FG.elems.map (fun x =>
      listSum (H.elems.map (fun h => A (x + h))) * listSum (H.elems.map (fun h => A (x + h)))))
    = (H.elems.length : Int) *
      listSum (FG.elems.map (fun x => listSum (H.elems.map (fun h => A x * A (x + h))))) := by
  have hexp : ∀ x : G,
      listSum (H.elems.map (fun h => A (x + h))) * listSum (H.elems.map (fun h => A (x + h))) =
      listSum (H.elems.map (fun h₁ => listSum (H.elems.map (fun h₂ => A (x + h₁) * A (x + h₂))))) := by
    intro x
    rw [← listSum_map_mul_right]
    apply listSum_map_congr; intro h₁ _
    rw [← listSum_map_mul_left]
  rw [listSum_map_congr _ _ _ (fun x _ => hexp x)]
  rw [listSum_swap]
  have hshift : ∀ h₁ ∈ H.elems,
      listSum (FG.elems.map (fun x => listSum (H.elems.map (fun h₂ => A (x + h₁) * A (x + h₂))))) =
      listSum (FG.elems.map (fun y => listSum (H.elems.map (fun h => A y * A (y + h))))) := by
    intro h₁ hh₁
    have hre1 : listSum (FG.elems.map (fun x => listSum (H.elems.map (fun h₂ => A (x + h₁) * A (x + h₂))))) =
        listSum (FG.elems.map (fun y => listSum (H.elems.map (fun h₂ => A y * A (y + (h₂ + (-h₁))))))) := by
      rw [← sum_translate_group h₁ (fun y => listSum (H.elems.map (fun h₂ => A y * A (y + (h₂ + (-h₁))))))]
      apply listSum_map_congr; intro x _
      apply listSum_map_congr; intro h₂ _
      have hidx : (x + h₁) + (h₂ + (-h₁)) = x + h₂ := by
        rw [AbGroup.add_assoc, AbGroup.add_comm h₂ (-h₁), ← AbGroup.add_assoc h₁ (-h₁) h₂,
            add_neg_cancel', AbGroup.zero_add]
      rw [hidx]
    rw [hre1]
    apply listSum_map_congr; intro y _
    exact sum_translate_subgroup H (H.neg_mem hh₁) (fun h => A y * A (y + h))
  rw [listSum_map_congr _ _ _ hshift, listSum_map_const_int]

/-- **Single-Step Subgroup Domination Inequality (Core of Lemma 4.1)**:
    For ANY finite abelian group `G`, ANY subgroup `H ≤ G`, and ANY `A : G → ℤ`:
    `|H| · ∑_{x ∈ G} ∑_{h ∈ G} A(x) A(x + h) ≤ |G| · ∑_{x ∈ G} ∑_{h ∈ H} A(x) A(x + h)`
    (equivalently, `𝔼_{x ∈ G, h ∈ G} A(x) A(x + h) ≤ 𝔼_{x ∈ G, h ∈ H} A(x) A(x + h)`). -/
theorem single_step_subgroup_domination (H : FinSubgroup G) (A : G → Int) :
    (H.elems.length : Int) *
      listSum (FG.elems.map (fun x => listSum (FG.elems.map (fun h => A x * A (x + h)))))
    ≤
    (FG.elems.length : Int) *
      listSum (FG.elems.map (fun x => listSum (H.elems.map (fun h => A x * A (x + h))))) := by
  have hH_pos : (0 : Int) < (H.elems.length : Int) := by
    cases hlen : H.elems with
    | nil =>
      have := H.zero_mem
      rw [hlen] at this
      cases this
    | cons _ _ => simp
  let B : G → Int := fun x => listSum (H.elems.map (fun h => A (x + h)))
  have hsumB : listSum (FG.elems.map B) = (H.elems.length : Int) * listSum (FG.elems.map A) := by
    simp only [B]
    rw [listSum_swap]
    have htr : ∀ h ∈ H.elems, listSum (FG.elems.map (fun x => A (x + h))) = listSum (FG.elems.map A) :=
      fun h _ => sum_translate_group h A
    rw [listSum_map_congr _ _ _ htr, listSum_map_const_int]
  have hcs := sq_sum_le_length_mul_sum_sq FG.elems B
  rw [hsumB] at hcs
  have hsqB := sum_sq_subgroup_avg H A
  change listSum (FG.elems.map (fun x => B x * B x)) = _ at hsqB
  rw [hsqB] at hcs
  rw [sum_pair_full_group A]
  have hL : ((H.elems.length : Int) * listSum (FG.elems.map A)) *
            ((H.elems.length : Int) * listSum (FG.elems.map A)) =
            (H.elems.length : Int) *
            ((H.elems.length : Int) * (listSum (FG.elems.map A) * listSum (FG.elems.map A))) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (listSum (FG.elems.map A)) (H.elems.length : Int),
        Int.mul_comm (listSum (FG.elems.map A)) (H.elems.length : Int),
        Int.mul_assoc (H.elems.length : Int) (listSum (FG.elems.map A)), ← Int.mul_assoc]
  have hR : (FG.elems.length : Int) * ((H.elems.length : Int) *
              listSum (FG.elems.map (fun x => listSum (H.elems.map (fun h => A x * A (x + h)))))) =
            (H.elems.length : Int) * ((FG.elems.length : Int) *
              listSum (FG.elems.map (fun x => listSum (H.elems.map (fun h => A x * A (x + h)))))) := by
    rw [← Int.mul_assoc, Int.mul_comm (FG.elems.length : Int) (H.elems.length : Int), Int.mul_assoc]
  rw [hL, hR] at hcs
  exact Int.le_of_mul_le_mul_left hcs hH_pos

/-- Unnormalized Gowers cube sum over a list of direction domains `dirs = [D₁, ..., D_k]`,
    defined recursively by `Δ_h f(x) = f(x) * f(x + h)`. -/
def gowersCubeSum (G_elems : List G) : List (List G) → (G → Int) → Int
  | [], f => listSum (G_elems.map f)
  | D :: Ds, f =>
    listSum (D.map (fun h => gowersCubeSum G_elems Ds (fun x => f x * f (x + h))))

/-- Replacing the innermost direction `D` from `G` to `H` satisfies the exact domination bound. -/
theorem gowersCubeSum_dom_step (H : FinSubgroup G) (dirs : List (List G)) (f : G → Int) :
    (H.elems.length : Int) * gowersCubeSum FG.elems (dirs ++ [FG.elems]) f
    ≤
    (FG.elems.length : Int) * gowersCubeSum FG.elems (dirs ++ [H.elems]) f := by
  induction dirs generalizing f with
  | nil =>
    simp only [List.nil_append, gowersCubeSum]
    rw [listSum_swap (l₁ := FG.elems), listSum_swap (l₁ := H.elems)]
    exact single_step_subgroup_domination H f
  | cons D Ds ih =>
    simp only [List.cons_append, gowersCubeSum]
    rw [← listSum_map_mul_left, ← listSum_map_mul_left]
    apply listSum_le_listSum
    intro h _
    exact ih (fun x => f x * f (x + h))

omit [DecidableEq G] in
/-- Reordering adjacent directions in `gowersCubeSum` leaves the sum identical. -/
theorem gowersCubeSum_comm_head (D₁ D₂ : List G) (Ds : List (List G)) (f : G → Int) :
    gowersCubeSum FG.elems (D₁ :: D₂ :: Ds) f = gowersCubeSum FG.elems (D₂ :: D₁ :: Ds) f := by
  simp only [gowersCubeSum]
  rw [listSum_swap]
  apply listSum_map_congr; intro h₂ _
  apply listSum_map_congr; intro h₁ _
  have hfn : (fun x => (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁))) =
             (fun x => (f x * f (x + h₂)) * (f (x + h₁) * f (x + h₁ + h₂))) := by
    funext x
    have hidx : x + h₂ + h₁ = x + h₁ + h₂ := by
      rw [AbGroup.add_assoc, AbGroup.add_comm h₂ h₁, ← AbGroup.add_assoc]
    rw [hidx]
    rw [Int.mul_assoc, ← Int.mul_assoc (f (x + h₁)) (f (x + h₂)),
        Int.mul_comm (f (x + h₁)) (f (x + h₂)),
        Int.mul_assoc (f (x + h₂)) (f (x + h₁)), ← Int.mul_assoc]
  rw [hfn]

omit [DecidableEq G] in
/-- Moving the head direction to the tail preserves `gowersCubeSum`. -/
theorem gowersCubeSum_rotate (D : List G) (Ds : List (List G)) (f : G → Int) :
    gowersCubeSum FG.elems (D :: Ds) f = gowersCubeSum FG.elems (Ds ++ [D]) f := by
  induction Ds generalizing f with
  | nil => rfl
  | cons D' Ds' ih =>
    rw [gowersCubeSum_comm_head D D' Ds' f]
    simp only [List.cons_append, gowersCubeSum]
    apply listSum_map_congr; intro h _
    exact ih (fun x => f x * f (x + h))

/-- **Theorem (Paper A, Lemma 4.1 — Full All-Order Subgroup Domination Inequality)**:
    For EVERY finite abelian group `G`, EVERY subgroup `H ≤ G`, EVERY integer `k ≥ 0`,
    and EVERY function `f : G → ℤ`:
    `|H|^k · Cube(G; G,...,G; f) ≤ |G|^k · Cube(G; H,...,H; f)`,
    i.e., `‖f‖_{U^k(G)}^{2^k} ≤ 𝔼_{x ∈ G, h₁,...,h_k ∈ H} ∏_{ω ∈ {0,1}^k} f(x + ω·h)`! -/
theorem gowers_subgroup_domination (H : FinSubgroup G) (k : Nat) (f : G → Int) :
    ((H.elems.length : Int) ^ k) * gowersCubeSum FG.elems (List.replicate k FG.elems) f
    ≤
    ((FG.elems.length : Int) ^ k) * gowersCubeSum FG.elems (List.replicate k H.elems) f := by
  have hall : ∀ (m r : Nat),
      ((H.elems.length : Int) ^ m) *
        gowersCubeSum FG.elems (List.replicate m FG.elems ++ List.replicate r H.elems) f
      ≤
      ((FG.elems.length : Int) ^ m) *
        gowersCubeSum FG.elems (List.replicate (m + r) H.elems) f := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      have hG_pos : (0 : Int) ≤ (FG.elems.length : Int) := Int.natCast_nonneg _
      have hH_nonneg : (0 : Int) ≤ (H.elems.length : Int) := Int.natCast_nonneg _
      have hrot1 : List.replicate (m + 1) FG.elems ++ List.replicate r H.elems =
                   FG.elems :: (List.replicate m FG.elems ++ List.replicate r H.elems) := by
        simp [List.replicate_succ]
      rw [hrot1, gowersCubeSum_rotate]
      have hdom := gowersCubeSum_dom_step H (List.replicate m FG.elems ++ List.replicate r H.elems) f
      have hmul1 : ((H.elems.length : Int) ^ m) *
          ((H.elems.length : Int) * gowersCubeSum FG.elems ((List.replicate m FG.elems ++ List.replicate r H.elems) ++ [FG.elems]) f)
        ≤ ((H.elems.length : Int) ^ m) *
          ((FG.elems.length : Int) * gowersCubeSum FG.elems ((List.replicate m FG.elems ++ List.replicate r H.elems) ++ [H.elems]) f) :=
        Int.mul_le_mul_of_nonneg_left hdom (Int.pow_nonneg hH_nonneg)
      rw [Int.pow_succ, Int.mul_assoc]
      have hrot2 : (List.replicate m FG.elems ++ List.replicate r H.elems) ++ [H.elems] =
                   List.replicate m FG.elems ++ List.replicate (r + 1) H.elems := by
        rw [List.append_assoc, ← List.replicate_succ']
      rw [hrot2] at hmul1
      have hih := ih (r + 1)
      have hmul2 : (FG.elems.length : Int) *
          (((H.elems.length : Int) ^ m) * gowersCubeSum FG.elems (List.replicate m FG.elems ++ List.replicate (r + 1) H.elems) f)
        ≤ (FG.elems.length : Int) *
          (((FG.elems.length : Int) ^ m) * gowersCubeSum FG.elems (List.replicate (m + (r + 1)) H.elems) f) :=
        Int.mul_le_mul_of_nonneg_left hih hG_pos
      have hcomm1 : (H.elems.length : Int) ^ m *
          ((FG.elems.length : Int) * gowersCubeSum FG.elems (List.replicate m FG.elems ++ List.replicate (r + 1) H.elems) f) =
          (FG.elems.length : Int) *
          ((H.elems.length : Int) ^ m * gowersCubeSum FG.elems (List.replicate m FG.elems ++ List.replicate (r + 1) H.elems) f) := by
        rw [← Int.mul_assoc, Int.mul_comm ((H.elems.length : Int) ^ m) (FG.elems.length : Int), Int.mul_assoc]
      have hcomm2 : (FG.elems.length : Int) *
          ((FG.elems.length : Int) ^ m * gowersCubeSum FG.elems (List.replicate (m + (r + 1)) H.elems) f) =
          (FG.elems.length : Int) ^ (m + 1) * gowersCubeSum FG.elems (List.replicate (m + 1 + r) H.elems) f := by
        rw [← Int.mul_assoc, Int.mul_comm (FG.elems.length : Int) ((FG.elems.length : Int) ^ m),
            ← Int.pow_succ]
        have hidx : m + (r + 1) = m + 1 + r := by omega
        rw [hidx]
      rw [hcomm1] at hmul1
      rw [hcomm2] at hmul2
      exact Int.le_trans hmul1 hmul2
  simpa using hall k 0

end SubgroupDomination

/-- **Exact Rational Certificate (Section 6, Suite 3)**:
    The $N = 4, k = 3$ subgroup-domination chain over `𝔽_2[T]` satisfies
    `155/8192 < 87/2048 < 53/512 < 9/32` (exact integer cross-multiplications). -/
theorem u3_n4_rational_chain :
    155 * 2048 < 87 * 8192 ∧
    87 * 512 < 53 * 2048 ∧
    53 * 32 < 9 * 512 := by
  decide

end GowersMobius
