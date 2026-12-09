import CannasHarness.ActualFlatMomentRank
import CannasHarness.CodexAIGCChapter27FlatChartKernel
import CannasHarness.CodexAIGCChapter27NativeRangeHessian
import CannasHarness.CodexAIGCChapter27HessianNormalSlice
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27ActualNormalDescent

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualFlatMomentRank
open Ch27FlatChartKernel Ch27NativeRangeHessian
open CannasHarness.Chapter27HessianNormalSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The restricted Hessian determines a unique continuous bilinear form on the normal
factor, via the actual tangent-to-level projection. The descended form is symmetric and
nondegenerate, and is precisely the restriction of the ambient Hessian to the normal factor. -/
def HasNormalDescent {K N W : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : K × N → W) (h : K × N → ℝ) : Prop :=
  let L := fderiv ℝ f 0
  let C := fderiv ℝ (fderiv ℝ h) 0
  let pullback := fun B : N →L[ℝ] N →L[ℝ] ℝ ↦ ∀ v w : L.ker,
    B v.val.2 w.val.2 = C v.val w.val
  Function.Surjective (fun v : L.ker ↦ v.val.2) ∧
  (∃! B, pullback B) ∧
  ∀ B, pullback B →
    (∀ x y : N, B x y = C (0,x) (0,y)) ∧
    (∀ x y : N, B x y = B y x) ∧
    Function.Injective B

theorem hasNormalDescent_of_ambient {K N W : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : K × N → W) (h : K × N → ℝ)
    (hker : (fderiv ℝ (fderiv ℝ h) 0).ker = (LinearMap.inl ℝ K N).range)
    (hsymm : ∀ u v, fderiv ℝ (fderiv ℝ h) 0 u v = fderiv ℝ (fderiv ℝ h) 0 v u)
    (hsurj : Function.Surjective fun k : K ↦ fderiv ℝ f 0 (k,0)) :
    HasNormalDescent f h := by
  let L := fderiv ℝ f 0
  let C := fderiv ℝ (fderiv ℝ h) 0
  let j := ContinuousLinearMap.inr ℝ K N
  let B := C.bilinearComp j j
  have hB (x y : N) : B x y = C (0,x) (0,y) := rfl
  have hz (k : K) : C (k,0) = 0 := by
    change (k,0) ∈ C.ker
    rw [hker]
    exact ⟨k,rfl⟩
  have hs (z : K × N) : z = (z.1,0) + (0,z.2) := by
    apply Prod.ext <;> simp
  have hleft (z w : K × N) : C z w = C (0,z.2) w := by
    conv_lhs => rw [hs z]
    rw [map_add, add_apply, hz]
    simp
  have hc (z w : K × N) : C z w = B z.2 w.2 := by
    rw [hleft z w, hsymm (0,z.2) w, hleft w (0,z.2), hsymm (0,w.2) (0,z.2)]
    rfl
  have hp : Surjective (fun v : L.ker ↦ v.val.2) := by
    intro n
    obtain ⟨k,hk⟩ := hsurj (-L (0,n))
    refine ⟨⟨(k,n), ?_⟩, rfl⟩
    change L (k,n) = 0
    have he : (k,n) = (k,0) + (0,n) := hs (k,n)
    change L (k,0) = -L (0,n) at hk
    rw [he, map_add, hk, neg_add_cancel]
  change HasNormalDescent f h
  unfold HasNormalDescent
  change Surjective (fun v : L.ker ↦ v.val.2) ∧
    (∃! A : N →L[ℝ] N →L[ℝ] ℝ, ∀ v w : L.ker, A v.val.2 w.val.2 = C v.val w.val) ∧ _
  have huniq (A : N →L[ℝ] N →L[ℝ] ℝ)
      (hA : ∀ v w : L.ker, A v.val.2 w.val.2 = C v.val w.val) : A = B := by
    ext x y
    obtain ⟨v,rfl⟩ := hp x
    obtain ⟨w,rfl⟩ := hp y
    exact (hA v w).trans (hc v w)
  refine ⟨hp, ⟨B, fun v w ↦ (hc v w).symm, huniq⟩, ?_⟩
  intro A hA
  rw [huniq A hA]
  refine ⟨hB, fun x y ↦ (hB x y).trans ((hsymm (0,x) (0,y)).trans (hB y x).symm), ?_⟩
  apply (injective_iff_map_eq_zero B).mpr
  intro x hx
  have hk : (0,x) ∈ C.ker := by
    change C (0,x) = 0
    apply ContinuousLinearMap.ext
    intro y
    rw [hc (0,x) y]
    change B x y.2 = 0
    rw [hx]
    rfl
  rw [hker] at hk
  obtain ⟨k,hk⟩ := hk
  exact (congrArg Prod.snd hk).symm

theorem actual_regular_partial_moment_normal_descent {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let e := chartAt E p
      let D := fderiv ℝ (fundamentalInChart ψ X p) (e p)
      let K := D.ker
      let N := D.toLinearMap.range
      let d : E →ₗ[ℝ] (I → ℝ) := LinearMap.pi
        (fun i ↦ (fderiv ℝ (componentInChart μ (Y i) p) (e p)).toLinearMap)
      Surjective d →
      ∃ κ : OpenPartialHomeomorph M (K × N), p ∈ κ.source ∧ κ p = 0 ∧
        HasNormalDescent
          (fun (y : K × N) (i : I) ↦ μ (κ.symm y) (Y i))
          (fun y ↦ μ (κ.symm y) X) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p hp e D K N d hd
  obtain ⟨κ,hκp,hκ0,hκ,hκs,hflat,hsur⟩ :=
    actual_flat_partial_moment_rank n ψ w μ hm hψ X Y p hp hd
  refine ⟨κ,hκp,hκ0,?_⟩
  let f : K × N → I → ℝ := fun y i ↦ μ (κ.symm y) (Y i)
  let L : K × N →L[ℝ] (I → ℝ) := fderiv ℝ f 0
  have hK0 : (0 : K × N) ∈ κ.target := hκ0 ▸ κ.map_source hκp
  have hμ (Z : TorusVector n) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q ↦ μ q Z) :=
    (ContinuousLinearMap.apply ℝ ℝ Z).contDiff.contMDiff.comp hm.smooth
  have hfi (i : I) : ContDiffOn ℝ ∞ (fun y ↦ f y i) κ.target :=
    ((hμ (Y i)).comp_contMDiffOn hκs).contDiffOn
  have hf : ContDiffOn ℝ ∞ f κ.target := contDiffOn_pi.mpr hfi
  have hfd : DifferentiableAt ℝ f 0 :=
    ((hf 0 hK0).contDiffAt (κ.open_target.mem_nhds hK0)).differentiableAt (by simp)
  have hpi (i : I) : ((ContinuousLinearMap.proj i).comp L) =
      fderiv ℝ (fun y ↦ f y i) 0 :=
    ((ContinuousLinearMap.proj i).hasFDerivAt.comp (0 : K × N) hfd.hasFDerivAt).fderiv.symm
  have hs : Surjective (fun k : K ↦ L (k,0)) := by
    intro a
    obtain ⟨k,hk⟩ := hsur a
    refine ⟨k,funext fun i ↦ ?_⟩
    have h := congrArg (fun Q : K × N →L[ℝ] ℝ ↦ Q (k,0)) (hpi i)
    exact h.trans (congrFun hk i)
  let H : M → ℝ := fun q ↦ μ q X
  let h : K × N → ℝ := H ∘ κ.symm
  let C : (K × N) →L[ℝ] (K × N) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ h) 0
  let T : Submodule ℝ (K × N) := (LinearMap.inl ℝ K N).range
  obtain ⟨hker,hsym,_,_⟩ := actualMomentHessian_generatorRange_nondegenerate n ψ w μ hm hψ X p hp
  have hdim : Module.finrank ℝ (fderiv ℝ (fderiv ℝ (H ∘ e.symm)) (e p)).ker =
      Module.finrank ℝ K := by
    change Module.finrank ℝ (fderiv ℝ (fderiv ℝ (componentInChart μ X p)) (e p)).ker = _
    rw [hker]
  have hcrit (q : M) (hq : q ∈ κ.source) (hz : (κ q).2 = 0) :
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q : E →L[ℝ] ℝ) = 0 := (hflat q hq).mpr hz
  obtain ⟨hT,_,_⟩ := chartHessian_ker_eq_tangent_and_normal_nondegenerate
    H (hμ X) κ p hκp hκ0 hκ hκs hcrit hdim hsym
  change C.ker = T at hT
  have hCs : ∀ u v, C u v = C v u := by
    have hhd : ContDiffOn ℝ ∞ h κ.target := ((hμ X).comp_contMDiffOn hκs).contDiffOn
    have hc := hhd.contDiffAt (κ.open_target.mem_nhds hK0)
    exact hc.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  exact hasNormalDescent_of_ambient f h hT hCs hs

end CannasHarness.Smooth.Ch27ActualNormalDescent
