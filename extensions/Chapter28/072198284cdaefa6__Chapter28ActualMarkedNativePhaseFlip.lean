import CannasHarness.Chapter28ActualOrbitTensorFromCenter
import Mathlib.Analysis.Complex.Circle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedNativePhaseFlip
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitTensorFromCenter

section Phase
variable {K H S : Type} [Group H]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The full actual character coordinates supply the antipodal
element in the same stabilizer, not a chosen external circle.
This uses genuine surjectivity of the whole phase marking. -/
theorem actualFullMarkedCharacters_has_simultaneous_negation
    (χ : H≃*(K→Circle)) (ρ : H→S→S) (Ψ : S≃L[ℝ](K→ℂ))
    (hEq : ∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i) :
    ∃h:H,∀w:S,ρ h w= -w := by
  let h := χ.symm (fun _ : K↦-(1:Circle))
  have hh : χ h=(fun _ :K↦-(1:Circle)) := χ.apply_symm_apply _
  refine ⟨h,?_⟩
  intro w
  apply Ψ.injective
  funext i
  rw [hEq,map_neg,hh]
  simp
end Phase

section Native
variable {L M D B S E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace D L] [TopologicalSpace M] [ChartedSpace E M]
local notation "X" => L×(B×S)
local notation "V" => D×(B×S)
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "Iᶠ" => 𝓘(ℝ,B×S)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance markedCharts : ChartedSpace V X := prodChartedSpace D L (B×S) (B×S)

def actualFiberNegationCLM : (B×S)→L[ℝ](B×S) :=
  (ContinuousLinearMap.fst ℝ B S).prod (-ContinuousLinearMap.snd ℝ B S)

/-- Actual native antipodal correction of the slice only. It is
a smooth involution at every point, not just a sign assignment on
the tangent. -/
def actualMarkedFiberFlip : Diffeomorph Iₓ Iₓ X X ∞ := by
  let f : X→X := fun z↦(z.1,z.2.1,-z.2.2)
  have hs : ContMDiff Iₓ Iₓ ∞ f := by
    rw [modelWithCornersSelf_prod]
    have hW : ContMDiff ((Iₗ).prod Iᶠ) Iᶠ ∞ (fun z:X↦(z.2.1,-z.2.2)) :=
      (actualFiberNegationCLM (B:=B) (S:=S)).contDiff.contMDiff.comp contMDiff_snd
    exact contMDiff_fst.prodMk hW
  exact ⟨⟨f,f,(by intro z; simp [f]),(by intro z; simp [f])⟩,hs,hs⟩

theorem actualMarkedFiberFlip_derivative (x:X) (v:V) :
    (mfderiv Iₓ Iₓ (actualMarkedFiberFlip (D:=D) (B:=B) (S:=S):X→X) x : V→L[ℝ]V) v=(v.1,v.2.1,-v.2.2) := by
  let f : X→L := Prod.fst
  let r : X→B×S := Prod.snd
  let F := ContinuousLinearMap.fst ℝ D (B×S)
  let R := ContinuousLinearMap.snd ℝ D (B×S)
  let W : (B×S)→L[ℝ](B×S) := actualFiberNegationCLM
  have hf : HasMFDerivAt Iₓ Iₗ f x F := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_fst (I:=Iₗ) (I':=Iᶠ) (x:=x)
  have hr : HasMFDerivAt Iₓ Iᶠ r x R := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_snd (I:=Iₗ) (I':=Iᶠ) (x:=x)
  have hW : HasMFDerivAt Iₓ Iᶠ (W ∘ r) x (W.comp R) := W.hasFDerivAt.hasMFDerivAt.comp x hr
  have hD := hf.prodMk hW
  rw [←modelWithCornersSelf_prod] at hD
  have h : (mfderiv Iₓ Iₓ (actualMarkedFiberFlip (D:=D) (B:=B) (S:=S):X→X) x : V→L[ℝ]V)=F.prod (W.comp R) := hD.mfderiv
  exact congrArg (fun A:V→L[ℝ]V↦A v) h

/-- The original full two-tensor in the true partial chart is
invariant under the corresponding native tangent sign flip.
Equivariance is used only on the genuine original chart source. -/
theorem actualMarkedChartTensor_of_antipodal_symmetry
    (e : PartialDiffeomorph Iₓ Iₘ X M ∞) (η : Form E M 2)
    (a : M→M) (ha:ContMDiff Iₘ Iₘ ∞ a)
    (hEq : ∀ z∈e.source,e (z.1,z.2.1,-z.2.2)=a (e z))
    (hInv : ∀ (m:M) (u v:E),let A : E→L[ℝ]E := mfderiv Iₘ Iₘ a m
      Form.eval₂ η (a m) (A u) (A v)=Form.eval₂ η m u v)
    (t:L) (b:B) (hp:(t,b,0)∈e.source) :
    ∀u v:V,actualChartTensor e η (t,b,0) (u.1,u.2.1,-u.2.2) (v.1,v.2.1,-v.2.2)=
      actualChartTensor e η (t,b,0) u v := by
  let C : Diffeomorph Iₓ Iₓ X X ∞ := actualMarkedFiberFlip
  let x : X := (t,b,0)
  have hC : C x=x := by change (t,b,-(0:S))=(t,b,0); rw [neg_zero]
  intro u v
  have hh := actualChartTensor_transport e η C a ha hEq hInv x hp (hC.symm ▸ hp) u v
  let d : V→L[ℝ]V := mfderiv Iₓ Iₓ (C:X→X) x
  have h : actualChartTensor e η (C x) (d u) (d v)=actualChartTensor e η x u v := hh
  have ht := (congrArg (fun z:X↦actualChartTensor e η z (d u) (d v)) hC).symm.trans h
  have hu : d u=(u.1,u.2.1,-u.2.2) := actualMarkedFiberFlip_derivative (D:=D) x u
  have hv : d v=(v.1,v.2.1,-v.2.2) := actualMarkedFiberFlip_derivative (D:=D) x v
  exact (congrArg₂ (actualChartTensor e η x) hu hv).symm.trans ht

variable {K H : Type} [Group H]

/-- The native phase invariance needed for whole-center gauge
alignment follows from the actual full-H marked slice realization and
the preserved original tensor, without a separate flip hypothesis. -/
theorem actualMarkedChartTensor_of_original_full_character_symmetry
    (e : PartialDiffeomorph Iₓ Iₘ X M ∞) (η : Form E M 2)
    (χ : H≃*(K→Circle)) (ρ : H→S→S) (Ψ : S≃L[ℝ](K→ℂ))
    (hρ : ∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (a : H→M→M) (ha:∀ h,ContMDiff Iₘ Iₘ ∞ (a h))
    (hEq : ∀h:H,∀z∈e.source,e (z.1,z.2.1,ρ h z.2.2)=a h (e z))
    (hInv : ∀ h (m:M) (u v:E),let A : E→L[ℝ]E := mfderiv Iₘ Iₘ (a h) m
      Form.eval₂ η (a h m) (A u) (A v)=Form.eval₂ η m u v)
    (t:L) (b:B) (hp:(t,b,0)∈e.source) :
    ∀u v:V,actualChartTensor e η (t,b,0) (u.1,u.2.1,-u.2.2) (v.1,v.2.1,-v.2.2)=
      actualChartTensor e η (t,b,0) u v := by
  obtain ⟨h,hh⟩ := actualFullMarkedCharacters_has_simultaneous_negation χ ρ Ψ hρ
  have he (z:X) (hz:z∈e.source) : e (z.1,z.2.1,-z.2.2)=a h (e z) := by
    have h := hEq h z hz
    rwa [hh] at h
  exact actualMarkedChartTensor_of_antipodal_symmetry e η (a h) (ha h) he (hInv h) t b hp

end Native
end CannasHarness.Chapter28ActualMarkedNativePhaseFlip

