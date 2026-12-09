import CannasHarness.CodexAIGCChapter25LocalPairingIntegral
import CannasHarness.CodexAIGCUnnumbered25CurvatureEquivariance

/-! Cannas §25.3 PDF166:b002–003,b008,b010 (printed p.158).
Actual horizontal and Ad-equivariant extension of local base coefficients
by a principal trivialization and zero outside its patch. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function
namespace CannasHarness.Smooth.Ch25Curvature

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B]

theorem connectionAdjointCLM_mul (g h : G) :
    adjointCLM (D := D) (g*h) = (adjointCLM (D := D) g).comp (adjointCLM (D := D) h) := by
  let C := fun (k x : G) => k*x*k⁻¹
  have hs (k : G) : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (C k) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have he : C (g*h) = C g ∘ C h := by
    funext x
    simp [C, mul_assoc]
  have hone : C h 1 = 1 := by simp [C]
  change (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (C (g*h)) 1 : D →L[ℝ] D) = _
  rw [he, mfderiv_comp (1 : G) ((hs g).mdifferentiableAt (by simp))
    ((hs h).mdifferentiableAt (by simp)), hone]
  rfl

variable (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)

/-- For a product trivialization with second component the group
coordinate, transport a base coefficient by Ad of that coordinate,
pull back along π, and extend by zero off the patch. -/
def principalTestOneForm (e : OpenPartialHomeomorph M (B × G))
    (b : B → F →L[ℝ] D) : LieValuedOneForm E M D := fun p =>
  show E →L[ℝ] D from by
    classical
    exact if p ∈ e.source then
      (adjointCLM (D := D) (e p).2).comp
        ((b (π p)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p : E →L[ℝ] F))
      else 0

include hπ in
omit [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem principalTest_projection_invariant (g : G) (p : M) :
    π (ψ.action g p) = π p := by
  have hm : ψ.action g p ∈ ψ.orbit p := ⟨g,rfl⟩
  rw [← hπ.fibers] at hm
  exact hm

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem principalTestOneForm_horizontal (e : OpenPartialHomeomorph M (B × G))
    (b : B → F →L[ℝ] D) (p : M) (v : E) (hv : v ∈ verticalSpace (E := E) (F := F) π p) :
    principalTestOneForm π e b p v = 0 := by
  classical
  unfold principalTestOneForm
  split
  · change (adjointCLM (D := D) (e p).2) (b (π p) ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p : E →L[ℝ] F) v)) = 0
    have hz : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p : E →L[ℝ] F) v = 0 := hv
    rw [hz,map_zero,map_zero]
  · rfl

include hπ in
theorem principalTestOneForm_equivariant (e : OpenPartialHomeomorph M (B × G))
    (U : Set B) (hs : e.source = π ⁻¹' U)
    (hg : ∀ p ∈ e.source, ∀ g : G, (e (ψ.action g p)).2 = g * (e p).2)
    (b : B → F →L[ℝ] D) (g : G) (p : M) (v : E) :
    principalTestOneForm π e b (ψ.action g p)
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p : E →L[ℝ] E) v) =
      adjointCLM (D := D) g (principalTestOneForm π e b p v) := by
  classical
  have hπg := principalTest_projection_invariant ψ π hπ g p
  have hmem : ψ.action g p ∈ e.source ↔ p ∈ e.source := by
    rw [hs]
    change π (ψ.action g p) ∈ U ↔ π p ∈ U
    rw [hπg]
  by_cases hp : p ∈ e.source
  · have he : π ∘ ψ.action g = π := funext (principalTest_projection_invariant ψ π hπ g)
    have hd := mfderiv_congr (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F)) (x := p) he
    have ha : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (ψ.action g) :=
      ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    rw [mfderiv_comp p (hπ.projection_smooth.mdifferentiableAt (by simp))
      (ha.mdifferentiableAt (by simp))] at hd
    have hdv := DFunLike.congr_fun hd v
    unfold principalTestOneForm
    rw [if_pos (hmem.mpr hp), if_pos hp]
    change adjointCLM (D := D) (e (ψ.action g p)).2
      (b (π (ψ.action g p)) ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π (ψ.action g p) : E →L[ℝ] F)
        ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p : E →L[ℝ] E) v))) = _
    rw [hg p hp g, hπg, connectionAdjointCLM_mul]
    exact congrArg (fun z : F => adjointCLM (D := D) g
      (adjointCLM (D := D) (e p).2 (b (π p) z))) hdv
  · unfold principalTestOneForm
    rw [if_neg (fun h => hp (hmem.mp h)), if_neg hp]
    change (0 : D) = adjointCLM (D := D) g 0
    rw [map_zero]

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem principalTestOneForm_zero_of_base_eq_zero (e : OpenPartialHomeomorph M (B × G))
    (b : B → F →L[ℝ] D) (p : M) (hb : b (π p) = 0) :
    (show E →L[ℝ] D from principalTestOneForm π e b p) = 0 := by
  classical
  unfold principalTestOneForm
  split
  · rw [hb, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  · rfl

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem principalTestOneForm_identity_slice (e : OpenPartialHomeomorph M (B × G))
    (b : B → F →L[ℝ] D) (p : M) (hp : p ∈ e.source) (hg : (e p).2 = 1) :
    (show E →L[ℝ] D from principalTestOneForm π e b p) =
      (b (π p)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p : E →L[ℝ] F) := by
  classical
  unfold principalTestOneForm
  rw [if_pos hp, hg]
  have hAd : adjointCLM (D := D) (1 : G) = ContinuousLinearMap.id ℝ D := by
    unfold adjointCLM
    rw [show (fun h : G => (1 : G)*h*(1 : G)⁻¹) = id from by funext h; simp]
    exact mfderiv_id
  rw [hAd, ContinuousLinearMap.id_comp]

#print axioms principalTestOneForm_zero_of_base_eq_zero
#print axioms principalTestOneForm_identity_slice
#print axioms connectionAdjointCLM_mul
#print axioms principalTestOneForm_horizontal
#print axioms principalTestOneForm_equivariant
end CannasHarness.Smooth.Ch25Curvature
