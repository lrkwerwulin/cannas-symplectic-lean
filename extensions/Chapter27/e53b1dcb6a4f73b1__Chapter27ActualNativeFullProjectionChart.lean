import CannasHarness.Chapter27ActualRelativeProjectionIFT
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

noncomputable section
open Set Function Topology ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Genuine full projection along a surjective linear derivative. -/
theorem actual_full_projection_derivative_equiv [FiniteDimensional ℝ Y] (D : E →L[ℝ] Y)
    (hD : Surjective D) :
    ∃ L : E ≃L[ℝ] (Y × LinearMap.ker D.toLinearMap), ∀ u : E, (L u).1=D u := by
  let K := LinearMap.ker D.toLinearMap
  obtain ⟨S,hS⟩ := actual_surj_clm_right_inverse D hD
  let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - S.comp D
  have hQ (v : E) : Q v∈K := by
    change D (v-S (D v))=0
    rw [map_sub,hS,sub_self]
  let QK := Q.codRestrict K hQ
  let A := D.prod QK
  let V : Y × K →L[ℝ] E :=
    (S.comp (ContinuousLinearMap.fst ℝ Y K)) + K.subtypeL.comp (ContinuousLinearMap.snd ℝ Y K)
  have hVA : LeftInverse V A := by
    intro v
    change S (D v)+(v-S (D v))=v
    abel
  have hAV : RightInverse V A := by
    rintro ⟨y,k⟩
    have hk : D (k : E)=0 := k.2
    have hy : D (S y+(k : E))=y := by rw [map_add,hS,hk,add_zero]
    change (D (S y+(k : E)),QK (S y+(k : E)))=(y,k)
    have hK' : QK (S y+(k : E))=k := by
      apply Subtype.ext
      change S y+(k : E)-S (D (S y+(k : E)))=(k : E)
      rw [hy]
      abel
    exact Prod.ext hy hK'
  let L : E ≃L[ℝ] Y × K :=
    { toLinearEquiv := LinearEquiv.ofLinear A.toLinearMap V.toLinearMap
        (LinearMap.ext hAV) (LinearMap.ext hVA)
      continuous_toFun := A.continuous
      continuous_invFun := V.continuous }
  exact ⟨L,fun _ => rfl⟩

section Native
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- In the true native extended chart at p, the ordinary Frechet
derivative of the actual inverse pullback is the native derivative at p.
This is the exact derivative of the real native inverse, not a chart
witness for the composed map. -/
theorem actual_extChart_inverse_derivative_at_center (f : M → Y)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ f) (p : M) :
    let e := extChartAt 𝓘(ℝ,E) p
    HasFDerivAt (f ∘ e.symm)
      (show E →L[ℝ] Y from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f p) (e p) := by
  let φ := extChartAt 𝓘(ℝ,E) p
  let x := φ p
  have hpC : p∈φ.source := mem_extChartAt_source p
  have hx : x∈φ.target := φ.map_source hpC
  have hpEq : φ.symm x=p := φ.left_inv hpC
  have hO : IsOpen φ.target := isOpen_extChartAt_target p
  have hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hSD : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) φ.symm x :=
    ((hi x hx).contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDS : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ.symm x = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,E)) (x := p)
    change (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) φ.symm (range 𝓘(ℝ,E)) x : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E at h
    rw [show range 𝓘(ℝ,E) = univ from ModelWithCorners.range_eq_univ 𝓘(ℝ,E),mfderivWithin_univ] at h
    exact h
  let A : E →L[ℝ] Y := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f (φ.symm x)
  let J : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ.symm x
  have hd : fderiv ℝ (f ∘ φ.symm) x = A.comp J := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x (hf.mdifferentiableAt (by simp)) hSD
  have hA : A=(show E →L[ℝ] Y from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f p) :=
    congrArg (fun q : M => (show E →L[ℝ] Y from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f q)) hpEq
  have hD : DifferentiableAt ℝ (f ∘ φ.symm) x :=
    (hf.mdifferentiableAt (by simp) |>.comp x hSD).differentiableAt
  have hJ : J = ContinuousLinearMap.id ℝ E := hDS
  exact (hd.trans ((congrArg₂ ContinuousLinearMap.comp hA hJ).trans (ContinuousLinearMap.comp_id _))) ▸ hD.hasFDerivAt

end Native

section Inverse
variable [CompleteSpace E]
theorem actual_full_rank_euclidean_projection_chart
    [FiniteDimensional ℝ Y] (g : E → Y) (u : E) (U : Set E)
    (hU : IsOpen U) (hu : u∈U) (hg : ContDiffOn ℝ ∞ g U)
    (D : E →L[ℝ] Y) (hDer : HasFDerivAt g D u) (hR : Surjective D) :
    ∃ a : OpenPartialHomeomorph E (Y × LinearMap.ker D.toLinearMap),
      u∈a.source ∧ a u=0 ∧ ∀ v : E, (a v).1=g v-g u := by
  let K := LinearMap.ker D.toLinearMap
  obtain ⟨L,hL⟩ := actual_full_projection_derivative_equiv D hR
  let B := (ContinuousLinearMap.snd ℝ Y K).comp L.toContinuousLinearMap
  let T : E → Y × K := fun v => (g v-g u,B (v-u))
  have ht : ContDiffAt ℝ ∞ T u := ((hg u hu).contDiffAt (hU.mem_nhds hu) |>.sub contDiffAt_const).prodMk
    (B.contDiff.contDiffAt.comp u (contDiffAt_id.sub contDiffAt_const))
  have hB : HasFDerivAt (fun v => B (v-u)) B u := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B u)
  have hEq : D.prod B = L.toContinuousLinearMap := ContinuousLinearMap.ext fun v => Prod.ext (hL v).symm rfl
  have hT : HasFDerivAt T L.toContinuousLinearMap u := hEq ▸ (hDer.sub_const (g u)).prodMk hB
  let a := ht.toOpenPartialHomeomorph T hT (by simp)
  exact ⟨a,ht.mem_toOpenPartialHomeomorph_source hT (by simp),by
    change (g u-g u,B (u-u))=0
    rw [sub_self,sub_self,map_zero]
    rfl,fun _ => rfl⟩
end Inverse

#print axioms actual_full_projection_derivative_equiv
#print axioms actual_extChart_inverse_derivative_at_center
#print axioms actual_full_rank_euclidean_projection_chart
end CannasHarness.Smooth.Ch27ActualRegularLeaf
