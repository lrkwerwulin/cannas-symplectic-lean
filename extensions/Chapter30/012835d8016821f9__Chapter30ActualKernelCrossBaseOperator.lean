import CannasHarness.Chapter30ActualKernelCrossBaseChartData

/-!
# Actual kernel operator across two different base coordinates

Each centre is in its own native chart. It need not belong to the
overlap or have its image equal the other centre. The two original
kernel transports are evaluated at the genuinely different coordinates.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff Ring

variable {B X E₀ E₁ : Type*} {V : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup X]
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  (c₀ c₁ : OpenPartialHomeomorph B X)
  (f₀ : ∀ p, V p ≃L[ℝ] E₀) (f₁ : ∀ p, V p ≃L[ℝ] E₁)
  (Q : ∀ p, V p →L[ℝ] V p) (a₀ a₁ : X)

local notation "P₀" => (actualProjectionInBaseChart c₀ f₀ Q)
local notation "P₁" => (actualProjectionInBaseChart c₁ f₁ Q)
local notation "S₀" => (kernelTransport P₀ a₀)
local notation "S₁" => (kernelTransport P₁ a₁)
local notation "K₀" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (P₀ a₀)))
local notation "K₁" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (P₁ a₁)))
local notation "b" => (actualKernelBaseChange c₀ c₁)
local notation "b'" => (actualKernelBaseChange c₁ c₀)
local notation "A" => (actualCrossBaseFrameChange c₀ f₀ f₁)

def crossBaseKernelWindow : Set X :=
  kernelWindow P₀ c₀.target a₀

local notation "W₀" => (crossBaseKernelWindow c₀ f₀ Q a₀)
local notation "W₁" => (crossBaseKernelWindow c₁ f₁ Q a₁)

def crossBaseKernelDomain : Set X :=
  crossBasePairWindow c₀ c₁ W₀ W₁

local notation "D₀" => (crossBaseKernelDomain c₀ c₁ f₀ f₁ Q a₀ a₁)
local notation "D₁" => (crossBaseKernelDomain c₁ c₀ f₁ f₀ Q a₁ a₀)

theorem crossBaseKernelDomain_mapsTo : MapsTo b D₀ D₁ :=
  crossBasePairWindow_mapsTo c₀ c₁ W₀ W₁

noncomputable def crossBaseKernelCoefficient
    (h₁ : Q (c₁.symm a₁) * Q (c₁.symm a₁) = Q (c₁.symm a₁)) (x : X) : K₀ →L[ℝ] K₁ :=
  (kernelCodomainProjection (P₁ a₁) (actualProjectionInBaseChart_idempotent c₁ f₁ Q a₁ h₁)).comp
    (((S₁ (b x))⁻¹ʳ).comp ((A x : E₀ →L[ℝ] E₁).comp ((S₀ x).comp (P₀ a₀).ker.subtypeL)))

theorem crossBaseKernelCoefficient_value (ha₀ : a₀ ∈ c₀.target) (ha₁ : a₁ ∈ c₁.target)
    (idem : ∀ p ∈ c₀.source ∪ c₁.source, Q p * Q p = Q p)
    {x : X} (hx : x ∈ D₀) (v : K₀) :
    (crossBaseKernelCoefficient c₀ c₁ f₀ f₁ Q a₀ a₁ (idem _ (Or.inr (c₁.map_target ha₁))) x v
      : E₁) = (S₁ (b x))⁻¹ʳ (A x (S₀ x v)) := by
  have Hx : x ∈ W₀ := hx.1.2
  have Hy : b x ∈ W₁ := hx.2
  have p₀ := actualProjectionInBaseChart_idempotent c₀ f₀ Q x (idem _ (Or.inl (c₀.map_target Hx.1)))
  have p₁ := actualProjectionInBaseChart_idempotent c₁ f₁ Q (b x)
    (idem _ (Or.inr (c₁.map_target Hy.1)))
  have q₀ := actualProjectionInBaseChart_idempotent c₀ f₀ Q a₀ (idem _ (Or.inl (c₀.map_target ha₀)))
  have q₁ := actualProjectionInBaseChart_idempotent c₁ f₁ Q a₁ (idem _ (Or.inr (c₁.map_target ha₁)))
  have hz : P₀ x (S₀ x v) = 0 :=
    projectionTransport_maps_kernel (P₀ x) (P₀ a₀) p₀ q₀ v v.2
  have hA : P₁ (b x) (A x (S₀ x v)) = 0 := by
    rw [actualCrossBaseProjections_intertwine c₀ c₁ f₀ f₁ Q hx.1.1, hz, map_zero]
  have hk : P₁ a₁ ((S₁ (b x))⁻¹ʳ (A x (S₀ x v))) = 0 :=
    projectionTransport_inverse_maps_kernel (P₁ (b x)) (P₁ a₁) p₁ q₁ Hy.2 _ hA
  exact kernelCodomainProjection_eq_of_mem _ q₁ _ hk

noncomputable def crossBaseKernelProduct
    (h₁ : Q (c₁.symm a₁) * Q (c₁.symm a₁) = Q (c₁.symm a₁))
    (w : X × K₀) : X × K₁ :=
  (b w.1, crossBaseKernelCoefficient c₀ c₁ f₀ f₁ Q a₀ a₁ h₁ w.1 w.2)

theorem crossBaseKernelProduct_leftInv (ha₀ : a₀ ∈ c₀.target) (ha₁ : a₁ ∈ c₁.target)
    (idem : ∀ p ∈ c₀.source ∪ c₁.source, Q p * Q p = Q p)
    (w : X × K₀) (hw : w.1 ∈ D₀) :
    crossBaseKernelProduct c₁ c₀ f₁ f₀ Q a₁ a₀ (idem _ (Or.inl (c₀.map_target ha₀)))
      (crossBaseKernelProduct c₀ c₁ f₀ f₁ Q a₀ a₁ (idem _ (Or.inr (c₁.map_target ha₁))) w) = w := by
  have hw' : b w.1 ∈ D₁ := crossBaseKernelDomain_mapsTo c₀ c₁ f₀ f₁ Q a₀ a₁ hw
  have hclock : b' (b w.1) = w.1 := (b).left_inv hw.1.1
  have idem' : ∀ p ∈ c₁.source ∪ c₀.source, Q p * Q p = Q p := fun p hp => idem p (Or.symm hp)
  refine Prod.ext hclock ?_
  apply Subtype.ext
  dsimp only [crossBaseKernelProduct]
  rw [crossBaseKernelCoefficient_value c₁ c₀ f₁ f₀ Q a₁ a₀ ha₁ ha₀ idem' hw',
    crossBaseKernelCoefficient_value c₀ c₁ f₀ f₁ Q a₀ a₁ ha₀ ha₁ idem hw,
    hclock, actualCrossBaseFrameChange_reverse_at c₀ c₁ f₀ f₁ hw.1.1,
    operator_apply_inverse_apply (S₁ (b w.1)) hw.2.2, ContinuousLinearEquiv.symm_apply_apply,
    operator_inverse_apply_apply (S₀ w.1) hw.1.2.2]

section Smooth

variable [NormedSpace ℝ X] {n : ℕ∞ω}

theorem crossBaseKernelDomain_isOpen [CompleteSpace E₀] [CompleteSpace E₁]
    (hP₀ : ContDiffOn ℝ n P₀ c₀.target) (hP₁ : ContDiffOn ℝ n P₁ c₁.target) :
    IsOpen D₀ :=
  crossBasePairWindow_isOpen c₀ c₁ W₀ W₁
    (kernelWindow_isOpen P₀ c₀.target a₀ c₀.open_target
      (kernelTransport_contDiffOn P₀ c₀.target a₀ hP₀).continuousOn)
    (kernelWindow_isOpen P₁ c₁.target a₁ c₁.open_target
      (kernelTransport_contDiffOn P₁ c₁.target a₁ hP₁).continuousOn)

theorem actualCrossBaseFrameChange_reverse_contDiffOn [CompleteSpace E₀]
    (hb' : ContDiffOn ℝ n b' (b').source)
    (hA : ContDiffOn ℝ n (fun x => (A x : E₀ →L[ℝ] E₁)) (b).source) :
    ContDiffOn ℝ n (fun y => (actualCrossBaseFrameChange c₁ f₁ f₀ y : E₁ →L[ℝ] E₀)) (b').source := by
  have hi : ContDiffOn ℝ n (fun x => ((A x).symm : E₁ →L[ℝ] E₀)) (b).source :=
    actualAmbientFrameInverse_contDiffOn (V := fun x => V (c₀.symm x))
      (fun x => f₀ (c₀.symm x)) (fun x => f₁ (c₀.symm x)) hA
  refine (hi.comp hb' (b').mapsTo).congr ?_
  intro y hy
  change (actualCrossBaseFrameChange c₁ f₁ f₀ y : E₁ →L[ℝ] E₀) =
    ((A (b' y)).symm : E₁ →L[ℝ] E₀)
  rw [actualCrossBaseFrameChange_reverse_at c₁ c₀ f₁ f₀ hy, ContinuousLinearEquiv.symm_symm]

theorem crossBaseKernelProduct_contDiffOn [CompleteSpace E₁]
    (hb : ContDiffOn ℝ n b (b).source)
    (hA : ContDiffOn ℝ n (fun x => (A x : E₀ →L[ℝ] E₁)) (b).source)
    (hP₀ : ContDiffOn ℝ n P₀ c₀.target) (hP₁ : ContDiffOn ℝ n P₁ c₁.target)
    (h₁ : Q (c₁.symm a₁) * Q (c₁.symm a₁) = Q (c₁.symm a₁)) :
    ContDiffOn ℝ n (crossBaseKernelProduct c₀ c₁ f₀ f₁ Q a₀ a₁ h₁) (Prod.fst ⁻¹' D₀) := by
  have hb₀ : ContDiffOn ℝ n b D₀ := hb.mono (fun _ hx => hx.1.1)
  have hA₀ : ContDiffOn ℝ n (fun x => (A x : E₀ →L[ℝ] E₁)) D₀ := hA.mono (fun _ hx => hx.1.1)
  have hS₀ : ContDiffOn ℝ n S₀ D₀ :=
    (kernelTransport_contDiffOn P₀ c₀.target a₀ hP₀).mono (fun _ hx => hx.1.2.1)
  have hS₁ : ContDiffOn ℝ n (fun x => (S₁ (b x))⁻¹ʳ) D₀ :=
    (kernelTransport_inverse_contDiffOn P₁ c₁.target a₁ hP₁).comp hb₀ (fun _ hx => hx.2)
  have hc : ContDiffOn ℝ n (crossBaseKernelCoefficient c₀ c₁ f₀ f₁ Q a₀ a₁ h₁) D₀ :=
    contDiffOn_const.clm_comp (hS₁.clm_comp (hA₀.clm_comp (hS₀.clm_comp contDiffOn_const)))
  exact (hb₀.comp contDiff_fst.contDiffOn (fun _ h => h)).prodMk
    ((hc.comp contDiff_fst.contDiffOn (fun _ h => h)).clm_apply contDiff_snd.contDiffOn)

end Smooth

end Cannas.ActualMovingKernel
