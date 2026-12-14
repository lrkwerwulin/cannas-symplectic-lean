import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeFiniteInvolutionAverage

section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def finiteInvolutionEven (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ E + A)

def finiteInvolutionOdd (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ E - A)

theorem finiteInvolutionEven_eigen (A : E →L[ℝ] E) (hA : Involutive A) (v : E) :
    A (finiteInvolutionEven A v) = finiteInvolutionEven A v := by
  change A ((1/2 : ℝ) • (v + A v)) = (1/2 : ℝ) • (v + A v)
  rw [map_smul,map_add,hA v,add_comm (A v) v]

theorem finiteInvolutionOdd_eigen (A : E →L[ℝ] E) (hA : Involutive A) (v : E) :
    A (finiteInvolutionOdd A v) = -finiteInvolutionOdd A v := by
  change A ((1/2 : ℝ) • (v - A v)) = -((1/2 : ℝ) • (v - A v))
  rw [map_smul,map_sub,hA v,← smul_neg,neg_sub]

theorem finiteInvolutionEven_add_odd (A : E →L[ℝ] E) (v : E) :
    finiteInvolutionEven A v + finiteInvolutionOdd A v = v := by
  change (1/2 : ℝ) • (v + A v) + (1/2 : ℝ) • (v - A v) = v
  rw [← smul_add]
  have h : (v + A v) + (v - A v) = v + v := by abel
  rw [h,← two_smul ℝ v,smul_smul]
  norm_num

end Linear

section Native
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)

def nativeFiniteInvolutionJet (f : M → M) (p : M) : E →L[ℝ] E := mfderiv I I f p

omit [IsManifold (modelWithCornersSelf ℝ E) ∞ M] in
theorem nativeFiniteInvolutionJet_sq (f : M → M) (hf : Involutive f)
    (hS : ContMDiff I I ∞ f) (p : M) (hp : f p = p) :
    (nativeFiniteInvolutionJet f p).comp (nativeFiniteInvolutionJet f p) =
      ContinuousLinearMap.id ℝ E := by
  let A := nativeFiniteInvolutionJet (E:=E) f p
  have hD : HasMFDerivAt I I f p A :=
    (hS.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt
  have hDf : HasMFDerivAt I I f (f p) A := hp.symm ▸ hD
  have h₂ : HasMFDerivAt I I (f ∘ f) p (A.comp A) := hDf.comp p hD
  have he : f ∘ f = id := funext hf
  have hId : HasMFDerivAt I I (id : M → M) p (ContinuousLinearMap.id ℝ E) :=
    hasMFDerivAt_id («I»:=I) p
  have h₂' : HasMFDerivAt I I (id : M → M) p (A.comp A) := he ▸ h₂
  exact h₂'.mfderiv.symm.trans hId.mfderiv

omit [IsManifold (modelWithCornersSelf ℝ E) ∞ M] in
theorem nativeFiniteInvolutionJet_involutive (f : M → M) (hf : Involutive f)
    (hS : ContMDiff I I ∞ f) (p : M) (hp : f p = p) :
    Involutive (nativeFiniteInvolutionJet (E:=E) f p) := by
  intro v
  exact congrArg (fun L : E →L[ℝ] E ↦ L v) (nativeFiniteInvolutionJet_sq f hf hS p hp)

def nativeFiniteInvolutionCentered (p : M) (q : M) : E := chartAt E p q - chartAt E p p

theorem nativeFiniteInvolutionChart_jet (p : M) :
    HasMFDerivAt I I (chartAt E p : M → E) p (ContinuousLinearMap.id ℝ E) := by
  have hc : HasMFDerivAt I I (extChartAt I p) p (ContinuousLinearMap.id ℝ E) :=
    ((mdifferentiableAt_extChartAt («I»:=I) (mem_chart_source E p)).hasMFDerivAt).congr_mfderiv
      mfderiv_extChartAt_self
  have he : (⇑(extChartAt I p)) = (chartAt E p : M → E) := by
    rw [extChartAt_coe]
    rfl
  exact he ▸ hc

theorem nativeFiniteInvolutionCentered_jet (p : M) :
    HasMFDerivAt I I (nativeFiniteInvolutionCentered (E:=E) p) p (ContinuousLinearMap.id ℝ E) := by
  have h0 : HasMFDerivAt I I (fun _ : M ↦ chartAt E p p) p (0 : E →L[ℝ] E) :=
    hasMFDerivAt_const («I»:=I) (I':=I) (chartAt E p p) p
  exact ((nativeFiniteInvolutionChart_jet p).sub h0).congr_mfderiv
    (sub_zero (ContinuousLinearMap.id ℝ E))

/-- A two-term average of the actual original preferred chart. The
center is not obtained from a supplied linearization. -/
def nativeFiniteInvolutionAverage (f : M → M) (p q : M) : E :=
  (1/2 : ℝ) •
    (nativeFiniteInvolutionCentered p q + nativeFiniteInvolutionJet (E:=E) f p
      (nativeFiniteInvolutionCentered p (f q)))

omit [IsManifold (modelWithCornersSelf ℝ E) ∞ M] in
theorem nativeFiniteInvolutionAverage_center (f : M → M) (p : M) (hp : f p = p) :
    nativeFiniteInvolutionAverage (E:=E) f p p = 0 := by
  simp [nativeFiniteInvolutionAverage,nativeFiniteInvolutionCentered,hp]

omit [IsManifold (modelWithCornersSelf ℝ E) ∞ M] in
theorem nativeFiniteInvolutionAverage_equivariant (f : M → M) (hf : Involutive f)
    (hS : ContMDiff I I ∞ f) (p : M) (hp : f p = p) (q : M) :
    nativeFiniteInvolutionAverage (E:=E) f p (f q) =
      nativeFiniteInvolutionJet f p (nativeFiniteInvolutionAverage f p q) := by
  let A := nativeFiniteInvolutionJet (E:=E) f p
  let c := nativeFiniteInvolutionCentered (E:=E) p
  have ha := nativeFiniteInvolutionJet_involutive (E:=E) f hf hS p hp
  change (1/2:ℝ) • (c (f q) + A (c (f (f q)))) =
    A ((1/2:ℝ) • (c q + A (c (f q))))
  rw [hf q,map_smul,map_add,ha (c (f q)),add_comm (A (c q)) (c (f q))]

theorem nativeFiniteInvolutionAverage_contMDiffOn (f : M → M) (hS : ContMDiff I I ∞ f)
    (p : M) :
    ContMDiffOn I I ∞ (nativeFiniteInvolutionAverage (E:=E) f p)
      ((chartAt E p).source ∩ f ⁻¹' (chartAt E p).source) := by
  let c := nativeFiniteInvolutionCentered (E:=E) p
  let A := nativeFiniteInvolutionJet (E:=E) f p
  let U := (chartAt E p).source ∩ f ⁻¹' (chartAt E p).source
  have hs : ContDiff ℝ ∞ (fun v : E ↦ v - chartAt E p p) :=
    contDiff_id.sub contDiff_const
  have hc : ContMDiffOn I I ∞ c (chartAt E p).source :=
    hs.contMDiff.comp_contMDiffOn (contMDiffOn_chart («I»:=I) (x:=p))
  have h₁ : ContMDiffOn I I ∞ c U := hc.mono inter_subset_left
  have h₂ : ContMDiffOn I I ∞ (c ∘ f) U := hc.comp hS.contMDiffOn (fun _ h ↦ h.2)
  have hA : ContMDiffOn I I ∞ (fun q ↦ A (c (f q))) U := A.contMDiff.comp_contMDiffOn h₂
  have hAdd : ContDiff ℝ ∞ (fun uv : E × E ↦ uv.1 + uv.2) :=
    contDiff_fst.add contDiff_snd
  have h₃ : ContMDiffOn I I ∞ (fun q ↦ c q + A (c (f q))) U :=
    hAdd.contMDiff.comp_contMDiffOn (h₁.prodMk_space hA)
  exact (((1/2 : ℝ) • ContinuousLinearMap.id ℝ E).contMDiff).comp_contMDiffOn h₃

theorem nativeFiniteInvolutionAverage_hasMFDerivAt (f : M → M) (hf : Involutive f)
    (hS : ContMDiff I I ∞ f) (p : M) (hp : f p = p) :
    HasMFDerivAt I I (nativeFiniteInvolutionAverage (E:=E) f p) p
      (ContinuousLinearMap.id ℝ E) := by
  let A := nativeFiniteInvolutionJet (E:=E) f p
  let c := nativeFiniteInvolutionCentered (E:=E) p
  have hc : HasMFDerivAt I I c p (ContinuousLinearMap.id ℝ E) := nativeFiniteInvolutionCentered_jet p
  have hcf : HasMFDerivAt I I c (f p) (ContinuousLinearMap.id ℝ E) := hp.symm ▸ hc
  have hf' : HasMFDerivAt I I f p A := (hS.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt
  have hc' : HasMFDerivAt I I (c ∘ f) p A :=
    (hcf.comp p hf').congr_mfderiv (ContinuousLinearMap.id_comp A)
  have hA : HasMFDerivAt I I A (c (f p)) A :=
    (A.hasFDerivAt (x:=c (f p))).hasMFDerivAt
  have hAc : HasMFDerivAt I I (A ∘ (c ∘ f)) p (ContinuousLinearMap.id ℝ E) :=
    (hA.comp p hc').congr_mfderiv (nativeFiniteInvolutionJet_sq f hf hS p hp)
  have hN : (1/2:ℝ) • (ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    ext v
    change (1/2:ℝ) • (v + v) = v
    rw [← two_smul ℝ v,smul_smul]
    norm_num
  exact ((hc.add hAc).const_smul (1/2:ℝ)).congr_mfderiv hN

end Native

#print axioms finiteInvolutionEven_eigen
#print axioms finiteInvolutionOdd_eigen
#print axioms finiteInvolutionEven_add_odd
#print axioms nativeFiniteInvolutionJet_sq
#print axioms nativeFiniteInvolutionAverage_equivariant
#print axioms nativeFiniteInvolutionAverage_contMDiffOn
#print axioms nativeFiniteInvolutionAverage_hasMFDerivAt
end CannasHarness.Chapter28NativeFiniteInvolutionAverage
