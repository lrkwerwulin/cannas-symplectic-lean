import CannasHarness.CodexAIGCUnnumbered29ActiveFacets

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
namespace CannasHarness.Delzant
variable {n d : ℕ}

private theorem ch29Pair_projection (v : Fin d → Fin n → ℤ)
    (x : Fin n → ℝ) (a : Fin d → ℝ) :
    (∑ j, x j * ch28RealProjection v a j) = ∑ i, a i * dualProjection v x i := by
  change (∑ j, x j * (∑ i, a i • ch28CastVector (v i)) j) = _
  simp only [Finset.sum_apply, Pi.smul_apply, ch28CastVector, smul_eq_mul, dualProjection,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual dual coordinate projection is injective when the real
normal-column map is onto. -/
theorem ch29DualProjection_injective (v : Fin d → Fin n → ℤ)
    (hs : Function.Surjective (ch28RealProjection v)) :
    Function.Injective (dualProjection v) := by
  intro x y he
  funext j
  obtain ⟨a,ha⟩ := hs (Pi.basisFun ℝ (Fin n) j)
  have h : (∑ i, x i * ch28RealProjection v a i) =
      ∑ i, y i * ch28RealProjection v a i := by
    calc
      _ = ∑ i, a i * dualProjection v x i := ch29Pair_projection v x a
      _ = ∑ i, a i * dualProjection v y i := by rw [he]
      _ = _ := (ch29Pair_projection v y a).symm
  rw [ha, Pi.basisFun_apply] at h
  have eval (u : Fin n → ℝ) :
      (∑ i, u i * (Pi.single j (1 : ℝ) : Fin n → ℝ) i) = u j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  simpa only [eval] using h

/-- An extreme point in the actual dual image has an extreme preimage. -/
theorem ch29Extreme_of_dualProjection_image (v : Fin d → Fin n → ℤ)
    (Δ : Set (Fin n → ℝ)) (hs : Function.Surjective (ch28RealProjection v))
    (p : Fin n → ℝ) (hp : p ∈ Δ)
    (h : dualProjection v p ∈ (dualProjection v '' Δ).extremePoints ℝ) :
    p ∈ Δ.extremePoints ℝ := by
  refine ⟨hp, ?_⟩
  intro x hx y hy hpSeg
  obtain ⟨a,b,ha,hb,hab,he⟩ := hpSeg
  apply ch29DualProjection_injective v hs
  apply h.2 ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  refine ⟨a,b,ha,hb,hab, ?_⟩
  rw [← he]
  funext i
  change a * dualProjection v x i + b * dualProjection v y i =
    dualProjection v (a • x + b • y) i
  simp only [dualProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- Lemma 29.3 in the book's dual-image formulation, for the literal
coordinate stabilizer and residual torus projection. -/
theorem ch29VertexStabilizerBijection (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    vertexStabilizerBijectionStatement v bounds := by
  intro hD hF z hz hzExt
  obtain ⟨p,hp⟩ := hz
  have hpD : p ∈ halfspacePolytope v bounds := by
    intro i
    rw [congrFun hp i]
    change bounds i - Real.pi * ‖z i‖ ^ 2 ≤ bounds i
    exact sub_le_self _ (by positivity)
  have hExt := ch29Extreme_of_dualProjection_image v _
    (ch28Projection_surjective_of_delzant v bounds hD hF).2 p hpD (hp ▸ hzExt)
  exact ch29VertexStabilizer_bijOn_of_vertex v bounds hD hF p hExt z hp.symm

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29DualProjection_injective
#print axioms CannasHarness.Delzant.ch29VertexStabilizerBijection
