import CannasHarness.CodexAIGCUnnumbered28OppositeFacets

/-! §28.3 / §29.3: lattice surjectivity and coordinate stabilizer comparison. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

open Set
namespace CannasHarness.Delzant
variable {n d : ℕ}

/-- The actual lattice and real projections in the first claim of §28.3
are surjective from the book's Delzant and primitive-facet assumptions. -/
theorem ch28Projection_surjective_of_delzant
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    Function.Surjective (ch28LatticeProjection v) ∧ Function.Surjective (ch28RealProjection v) :=
  ch28Projection_surjective_of_vertex v bounds
    (ch28VertexNormalBasis_of_delzant_matching v bounds hD hF
      (ch28OppositeFacetMatching_of_delzant v bounds hD))

private theorem ch29Section_cast
    (s : (Fin n → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (a : Fin n → ℤ) :
    ch28RealSection s (ch28CastVector a) = ch28CastVector (s a) := by
  have suma : a = ∑ i : Fin n, a i • Pi.basisFun ℤ (Fin n) i := by
    simpa only [Pi.basisFun_repr] using ((Pi.basisFun ℤ (Fin n)).sum_repr a).symm
  have sumra : ch28CastVector a = ∑ i : Fin n, (a i : ℝ) • Pi.basisFun ℝ (Fin n) i := by
    simpa only [Pi.basisFun_repr, ch28CastVector] using
      ((Pi.basisFun ℝ (Fin n)).sum_repr (ch28CastVector a)).symm
  rw [sumra, map_sum]
  simp only [map_smul, ch28RealSection, Module.Basis.constr_basis]
  conv_rhs => rw [suma, map_sum]
  ext j
  simp only [ch28CastVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_sum, Int.cast_mul, map_smul]

/-- The actual circle torus map of an integral basis is bijective. -/
theorem ch29TorusProjection_of_basis_bijective (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    Function.Bijective (torusProjection b) := by
  let s := b.equivFun.toLinearMap
  have hL (x : Fin n → ℤ) : ch28LatticeProjection b x = b.equivFun.symm x := by
    have he : b.equivFun (b.equivFun.symm x) = x := b.equivFun.apply_symm_apply x
    change (∑ i, x i • b i) = _
    have HE := b.sum_repr (b.equivFun.symm x)
    have hi (i : Fin n) : b.repr (b.equivFun.symm x) i = x i := congrFun he i
    simpa only [hi] using HE
  have hr : (ch28RealProjection b).comp (ch28RealSection s) = LinearMap.id := by
    apply ch28RealProjection_comp_section
    apply LinearMap.ext
    intro x
    exact (hL (s x)).trans (b.equivFun.symm_apply_apply x)
  have hl : (ch28RealSection s).comp (ch28RealProjection b) = LinearMap.id := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro i
    rw [LinearMap.comp_apply, ch28ColumnMap_basisFun]
    have hh := ch29Section_cast s (b i)
    rw [show s (b i) = Pi.basisFun ℤ (Fin n) i by
      funext j
      change b.equivFun (b i) j = _
      by_cases h : j = i <;> simp [Pi.basisFun_apply, h, Ne.symm]] at hh
    change ch28RealSection s (ch28CastVector (b i)) = _
    rw [hh]
    ext j
    by_cases hij : j = i <;> simp [ch28CastVector, Pi.basisFun_apply, hij, Pi.single_eq_of_ne]
  constructor
  · intro a c hac
    obtain ⟨u,rfl⟩ := ch28TorusLift_surjective a
    obtain ⟨w,rfl⟩ := ch28TorusLift_surjective c
    have hdiff {x y : Fin n → ℝ} : ch28TorusLift (x-y) = ch28TorusLift x / ch28TorusLift y := by
      ext j : 1
      change Circle.exp (2 * Real.pi * (x j - y j)) = _ / _
      rw [mul_sub, Circle.exp_sub]; rfl
    have hk : ch28TorusLift (ch28RealProjection b (u-w)) = 1 := by
      rw [map_sub, hdiff, ← ch28TorusProjection_lift, ← ch28TorusProjection_lift, hac, div_self']
    obtain ⟨k,hk⟩ := (ch28TorusLift_eq_one_iff _).mp hk
    have H : u-w = ch28CastVector (s k) := by
      have HH := LinearMap.congr_fun hl (u-w)
      exact HH.symm.trans (by rw [LinearMap.comp_apply, hk, ch29Section_cast])
    have Hone := (ch28TorusLift_eq_one_iff _).mpr ⟨s k,H⟩
    rw [hdiff] at Hone
    exact div_eq_one.mp Hone
  · intro c
    obtain ⟨w,rfl⟩ := ch28TorusLift_surjective c
    have hh : ch28RealProjection b (ch28RealSection s w) = w := LinearMap.congr_fun hr w
    exact ⟨ch28TorusLift (ch28RealSection s w), by rw [ch28TorusProjection_lift, hh]⟩

/-- For coordinates supported in the chosen facets, restricting to
those facets gives precisely the torus map of their normal basis. -/
theorem ch29TorusProjection_restrict_supported
    (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
    (a : Fin d → Circle) (ha : ∀ j ∉ range face, a j = 1) :
    torusProjection v a = torusProjection b (a ∘ face) := by
  classical
  funext k
  change (∏ i, a i ^ v i k) = ∏ j, a (face j) ^ b j k
  have h : (∏ i ∈ Finset.univ.map face, a i ^ v i k) = ∏ i, a i ^ v i k :=
    Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ by
      rw [ha i (by simpa using hi), one_zpow])
  rw [← h, Finset.prod_map]
  simp only [hb]

/-- A coordinate subtorus is mapped bijectively onto the residual torus
if its selected normal rows are an integral basis. -/
theorem ch29TorusProjection_bijOn_support
    (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i) :
    BijOn (torusProjection v) {a | ∀ j ∉ range face, a j = 1} univ := by
  classical
  have hB := ch29TorusProjection_of_basis_bijective b
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro a ha c hc h
    rw [ch29TorusProjection_restrict_supported v face b hb a ha,
      ch29TorusProjection_restrict_supported v face b hb c hc] at h
    have he := hB.1 h
    funext j
    by_cases hj : j ∈ range face
    · obtain ⟨i,rfl⟩ := hj
      exact congrFun he i
    · rw [ha j hj, hc j hj]
  · intro y _
    obtain ⟨x,hx⟩ := hB.2 y
    let a (j : Fin d) : Circle := if h : j ∈ range face then x h.choose else 1
    have ha : ∀ j ∉ range face, a j = 1 := by intro j hj; exact dif_neg hj
    have he : a ∘ face = x := by
      funext i
      have hi : face i ∈ range face := ⟨i,rfl⟩
      change (if h : face i ∈ range face then x h.choose else 1) = x i
      rw [dif_pos hi, face.injective hi.choose_spec]
    exact ⟨a, ha, by rw [ch29TorusProjection_restrict_supported v face b hb a ha, he, hx]⟩

/-- For the actual complex-coordinate action, any nonzero coordinate
forces the corresponding stabilizer coordinate to be the unit. -/
theorem ch29DiagonalAction_eq_self_iff (a : Fin d → Circle) (z : Fin d → ℂ) :
    diagonalAction a z = z ↔ ∀ i, z i ≠ 0 → a i = 1 := by
  constructor
  · intro h i hzi
    have hi : (a i : ℂ) * z i = 1 * z i := by simpa [diagonalAction] using congrFun h i
    exact Subtype.ext (mul_right_cancel₀ hzi hi)
  · intro h
    funext i
    by_cases hi : z i = 0
    · simp [diagonalAction,hi]
    · simp [diagonalAction,h i hi]

/-- For a zero-level point represented by x, its zero coordinates are
exactly the active inequalities at x. -/
theorem ch29Active_iff_zero_of_moment (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : Fin n → ℝ) (z : Fin d → ℂ)
    (hz : ambientMoment bounds z = dualProjection v x) (i : Fin d) :
    dualProjection v x i = bounds i ↔ z i = 0 := by
  have he := congrFun hz i
  change bounds i - Real.pi * ‖z i‖ ^ 2 = dualProjection v x i at he
  constructor
  · intro h
    rw [h] at he
    have hZ : Real.pi * ‖z i‖ ^ 2 = 0 := by linarith
    have hn := (mul_eq_zero.mp hZ).resolve_left Real.pi_ne_zero
    rw [sq] at hn
    exact norm_eq_zero.mp ((mul_eq_zero.mp hn).elim id id)
  · intro h
    simpa [h] using he.symm

/-- Freeness for a point of the actual level with a moment representative
whose active indices are contained in one integral normal basis. -/
theorem ch29FreeLevel_of_active_subset
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : Fin n → ℝ) (z : Fin d → ℂ)
    (hz : ambientMoment bounds z = dualProjection v x)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i)
    (hcover : ∀ i, dualProjection v x i = bounds i → i ∈ range face)
    (a : Fin d → Circle) (ha : torusProjection v a = 1)
    (hfix : diagonalAction a z = z) : a = 1 := by
  have hs : a ∈ {a : Fin d → Circle | ∀ j ∉ range face, a j = 1} := by
    intro j hj
    apply (ch29DiagonalAction_eq_self_iff a z).mp hfix j
    intro he
    exact hj (hcover j ((ch29Active_iff_zero_of_moment v bounds x z hz j).mpr he))
  have hone : (1 : Fin d → Circle) ∈ {a : Fin d → Circle | ∀ j ∉ range face, a j = 1} :=
    fun _ _ ↦ rfl
  have ho : torusProjection v (1 : Fin d → Circle) = 1 := by funext i; simp [torusProjection]
  exact (ch29TorusProjection_bijOn_support v face b hb).2.1 hs hone
    (ha.trans ho.symm)

/-- The literal stabilizer maps bijectively onto the residual torus when
the chosen integral normal basis is exactly the active index set. -/
theorem ch29VertexStabilizer_bijOn_of_active_eq
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : Fin n → ℝ) (z : Fin d → ℂ) (hz : ambientMoment bounds z = dualProjection v x)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i)
    (hcover : ∀ i, dualProjection v x i = bounds i ↔ i ∈ range face) :
    BijOn (torusProjection v) {a : Fin d → Circle | diagonalAction a z = z} univ := by
  have he : {a : Fin d → Circle | diagonalAction a z = z} =
      {a : Fin d → Circle | ∀ j ∉ range face, a j = 1} := by
    ext a
    simp only [mem_setOf_eq, ch29DiagonalAction_eq_self_iff]
    have h (i : Fin d) : z i = 0 ↔ i ∈ range face :=
      (ch29Active_iff_zero_of_moment v bounds x z hz i).symm.trans (hcover i)
    simp only [Ne, h]
  rw [he]
  exact ch29TorusProjection_bijOn_support v face b hb

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch28Projection_surjective_of_delzant
#print axioms CannasHarness.Delzant.ch29TorusProjection_bijOn_support

#print axioms CannasHarness.Delzant.ch29FreeLevel_of_active_subset
#print axioms CannasHarness.Delzant.ch29VertexStabilizer_bijOn_of_active_eq
