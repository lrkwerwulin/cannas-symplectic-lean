import CannasHarness.Chapter30MarkedRadialSignedIdentity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The true continuous alternating pullback of a smooth
two-form by the represented map. Smoothness is in the full
alternating-map norm. Exterior naturality is an actual
three-tensor equality on the open comparison source. It uses
native first derivatives and cancellation of actual symmetric
second-derivative terms, not an exterior or closedness witness. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 760000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {E N₀ N₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "A₀" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "A₁" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov₀" => (X →L[ℝ] ℝ)
local notation "Cov₁" => (Y →L[ℝ] ℝ)

def markedTwoPullback (f : X → Y) (B : Y → A₁) (p : X) : A₀ :=
  (B (f p)).compContinuousLinearMap (fderiv ℝ f p)

theorem markedTwoPullback_slots (f : X → Y) (B : Y → A₁) (p u v : X) :
    markedTwoPullback f B p ![u,v] = B (f p) ![fderiv ℝ f p u,fderiv ℝ f p v] := by
  change B (f p) ((fderiv ℝ f p) ∘ ![u,v]) = _
  apply congrArg (fun w : Fin 2 → Y => B (f p) w)
  funext i
  fin_cases i <;> rfl

private def pairAltAssembly : (X →L[ℝ] Cov₀) →L[ℝ] A₀ :=
  (1/2 : ℝ) • ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ).comp
    ((ContinuousLinearMap.compL ℝ X Cov₀ (X [⋀^Fin 1]→L[ℝ] ℝ)) markedCovToOne))

private theorem pairAltAssembly_slots (D : X →L[ℝ] Cov₀) (u v : X) :
    pairAltAssembly D ![u,v] = (1/2 : ℝ) * (D u v - D v u) := by
  have hD : HasFDerivAt (fun p => D p) D (0 : X) := D.hasFDerivAt
  have hL : HasFDerivAt (fun A : Cov₀ => (markedCovToOne (E := E) (N := N₀)) A)
      markedCovToOne (D 0) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Cov₀)
      (F := X [⋀^Fin 1]→L[ℝ] ℝ) markedCovToOne
  have he : pairAltAssembly D = (1/2 : ℝ) • markedExteriorOne (fun p => D p) (0 : X) := by
    rw [markedExteriorOne,(hL.comp (0 : X) hD).fderiv]
    rfl
  rw [he,ContinuousAlternatingMap.smul_apply,smul_eq_mul,markedExteriorOne_on_slots hD]
  rfl

private def pullbackRightSlot : (X →L[ℝ] Y) →L[ℝ] Cov₁ →L[ℝ] Cov₀ :=
  (ContinuousLinearMap.compL ℝ X Y ℝ).flip

private theorem pairAltAssembly_exact (B : A₁) (J : X →L[ℝ] Y) :
    pairAltAssembly ((pullbackRightSlot J).comp (markedTwoContract B |>.comp J)) =
      B.compContinuousLinearMap J := by
  ext v
  have hv : (![v 0,v 1] : Fin 2 → X) = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv,pairAltAssembly_slots]
  change (1/2 : ℝ) *
    (markedTwoContract B (J (v 0)) (J (v 1)) - markedTwoContract B (J (v 1)) (J (v 0))) =
    B (J ∘ ![v 0,v 1])
  have hv' : (J ∘ ![v 0,v 1]) = ![J (v 0),J (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv',markedTwoContract_apply,markedTwoContract_apply,markedTwo_slotsSwap B (J (v 0)) (J (v 1))]
  ring

theorem markedTwoPullback_smoothOn {f : X → Y} {B : Y → A₁} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hB : ContDiffOn ℝ ∞ B V)
    (hUV : MapsTo f U V) :
    ContDiffOn ℝ ∞ (markedTwoPullback f B) U := by
  let J := fderiv ℝ f
  let K : A₁ →L[ℝ] Y →L[ℝ] Cov₁ := markedTwoContract
  have hJ : ContDiffOn ℝ ∞ J U := (contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf |>.2
  let Q : (X →L[ℝ] Y) →L[ℝ] Cov₁ →L[ℝ] Cov₀ := pullbackRightSlot
  let L : (X →L[ℝ] Cov₀) →L[ℝ] A₀ := pairAltAssembly
  have hK' : ContDiff ℝ ∞ (fun a : A₁ => K a) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := A₁) (F := Y →L[ℝ] Cov₁) K
  have hB' : ContDiffOn ℝ ∞ (fun p : X => B (f p)) U := hB.comp hf hUV
  have hK : ContDiffOn ℝ ∞ (fun p : X => K (B (f p))) U :=
    hK'.fun_comp_contDiffOn hB'
  have hQ : ContDiff ℝ ∞ (fun j : X →L[ℝ] Y => Q j) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] Y) (F := Cov₁ →L[ℝ] Cov₀) Q
  have hR : ContDiffOn ℝ ∞ (fun p : X => Q (J p)) U :=
    hQ.fun_comp_contDiffOn hJ
  have hL : ContDiff ℝ ∞ (fun D : X →L[ℝ] Cov₀ => L D) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] Cov₀) (F := A₀) L
  have hC : ContDiffOn ℝ ∞
      (fun p => (Q (J p)).comp ((K (B (f p))).comp (J p))) U :=
    hR.clm_comp (hK.clm_comp hJ)
  exact (hL.fun_comp_contDiffOn hC).congr
    (fun p _ => (pairAltAssembly_exact (B (f p)) (J p)).symm)

theorem markedTwoPullback_spatial_jet {f : X → Y} {B : Y → A₁} {p : X}
    (hf : ContDiffAt ℝ ∞ f p) (hB : DifferentiableAt ℝ B (f p))
    (hp : DifferentiableAt ℝ (markedTwoPullback f B) p) (u v w : X) :
    fderiv ℝ (markedTwoPullback f B) p u ![v,w] =
      fderiv ℝ B (f p) (fderiv ℝ f p u) ![fderiv ℝ f p v,fderiv ℝ f p w] +
        B (f p) ![fderiv ℝ (fderiv ℝ f) p u v,fderiv ℝ f p w] +
        B (f p) ![fderiv ℝ f p v,fderiv ℝ (fderiv ℝ f) p u w] := by
  let J := fderiv ℝ f
  let H := fderiv ℝ J p
  let Ev : A₀ →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ X ℝ ![v,w]
  let K : A₁ →L[ℝ] Y →L[ℝ] Cov₁ := markedTwoContract
  let F : X → ℝ := fun q => K (B (f q)) (J q v) (J q w)
  have hEval : HasFDerivAt F (Ev.comp (fderiv ℝ (markedTwoPullback f B) p)) p := by
    have he : F = Ev ∘ markedTwoPullback f B := by
      funext q
      change markedTwoContract (B (f q)) (J q v) (J q w) = markedTwoPullback f B q ![v,w]
      rw [markedTwoPullback_slots,markedTwoContract_apply]
    rw [he]
    exact Ev.hasFDerivAt.comp p hp.hasFDerivAt
  have hregular : (1 : ℕ∞ω)+1 ≤ ∞ := by
    change (((1+1 : ENat) : ℕ∞ω)) ≤ ∞
    exact WithTop.coe_le_coe.mpr le_top
  have hJ : HasFDerivAt J H p :=
    ((hf.fderiv_right (m := 1) hregular).differentiableAt (by simp)).hasFDerivAt
  have hSlot (a : X) : HasFDerivAt (fun q => J q a) (H.flip a) p := by
    exact (ContinuousLinearMap.apply ℝ Y a).hasFDerivAt.comp p hJ
  have hB' : HasFDerivAt (fun q => K (B (f q)))
      (K.comp ((fderiv ℝ B (f p)).comp (J p))) p :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := X) (F := A₁) (G := Y →L[ℝ] Cov₁)
      (f := fun q => B (f q)) (g := fun a => K a) p
      (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := A₁) (F := Y →L[ℝ] Cov₁) K)
      (hB.hasFDerivAt.comp p (hf.differentiableAt (by simp)).hasFDerivAt)
  have hF := (hB'.clm_apply (hSlot v)).clm_apply (hSlot w)
  have hh := congrArg (fun L : X →L[ℝ] ℝ => L u) (hEval.unique (show HasFDerivAt F _ p from hF))
  simp only [Ev, K, J, H, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply, add_apply, ContinuousLinearMap.flip_apply, markedTwoContract_apply] at hh
  rw [hh]
  ring

theorem markedExteriorTwo_on_slots₃ {B : X → A₀} (p u v w : X) :
    markedExteriorTwo B p ![u,v,w] =
      fderiv ℝ B p u ![v,w] - fderiv ℝ B p v ![u,w] + fderiv ℝ B p w ![u,v] := by
  have h₀ : Fin.removeNth (0 : Fin 3) ![u,v,w] = ![v,w] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Fin.removeNth (1 : Fin 3) ![u,v,w] = ![u,w] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : Fin.removeNth (2 : Fin 3) ![u,v,w] = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  rw [markedExteriorTwo,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_three,h₀,h₁,h₂]
  change (1 : ℤ) • fderiv ℝ B p u ![v,w] + (-1 : ℤ) • fderiv ℝ B p v ![u,w] +
    (1 : ℤ) • fderiv ℝ B p w ![u,v] = _
  simp only [one_zsmul,neg_zsmul,sub_eq_add_neg]

/-- True native exterior naturality for the degree-two pullback.
The right hand side pulls the resulting three-tensor back by the
same actual first Fréchet derivative on the same open source. -/
theorem markedTwoPullback_exterior_naturalOn {f : X → Y} {B : Y → A₁} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f U) (hB : ContDiffOn ℝ ∞ B V)
    (hUV : MapsTo f U V) {p : X} (hp : p ∈ U) :
    markedExteriorTwo (markedTwoPullback f B) p =
      (markedExteriorTwo B (f p)).compContinuousLinearMap (fderiv ℝ f p) := by
  let j := fderiv ℝ f p
  let H := fderiv ℝ (fderiv ℝ f) p
  have hf' : ContDiffAt ℝ ∞ f p := (hf p hp).contDiffAt (hU.mem_nhds hp)
  have hB' : DifferentiableAt ℝ B (f p) :=
    ((hB _ (hUV hp)).contDiffAt (hV.mem_nhds (hUV hp))).differentiableAt (by simp)
  have hpb : DifferentiableAt ℝ (markedTwoPullback f B) p :=
    (((markedTwoPullback_smoothOn hU hf hB hUV) p hp).contDiffAt
      (hU.mem_nhds hp)).differentiableAt (by simp)
  have h₂ : (2 : ℕ∞ω) ≤ ∞ := by
    change ((2 : ENat) : ℕ∞ω) ≤ ∞
    exact WithTop.coe_le_coe.mpr le_top
  have hSym (a b : X) : H a b = H b a := hf'.isSymmSndFDerivAt (by simpa using h₂) a b
  apply ContinuousAlternatingMap.ext
  intro a
  let u := a 0
  let v := a 1
  let w := a 2
  have hpack : (![u,v,w] : Fin 3 → X) = a := by
    funext i
    fin_cases i <;> rfl
  have hj : (j ∘ ![u,v,w]) = ![j u,j v,j w] := by
    funext i
    fin_cases i <;> rfl
  rw [← hpack]
  change markedExteriorTwo (markedTwoPullback f B) p ![u,v,w] =
    markedExteriorTwo B (f p) (j ∘ ![u,v,w])
  rw [hj,markedExteriorTwo_on_slots₃ p u v w,
    markedExteriorTwo_on_slots₃ (f p) (j u) (j v) (j w)]
  rw [markedTwoPullback_spatial_jet hf' hB' hpb u v w,
    markedTwoPullback_spatial_jet hf' hB' hpb v u w,
    markedTwoPullback_spatial_jet hf' hB' hpb w u v]
  change
    (fderiv ℝ B (f p) (j u) ![j v,j w] + B (f p) ![H u v,j w] + B (f p) ![j v,H u w]) -
    (fderiv ℝ B (f p) (j v) ![j u,j w] + B (f p) ![H v u,j w] + B (f p) ![j u,H v w]) +
    (fderiv ℝ B (f p) (j w) ![j u,j v] + B (f p) ![H w u,j v] + B (f p) ![j u,H w v]) =
      fderiv ℝ B (f p) (j u) ![j v,j w] - fderiv ℝ B (f p) (j v) ![j u,j w] +
        fderiv ℝ B (f p) (j w) ![j u,j v]
  rw [hSym v u,hSym w u,hSym w v,markedTwo_slotsSwap (B (f p)) (j v) (H u w)]
  ring

theorem markedTwoPullback_closedOn {f : X → Y} {B : Y → A₁} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f U) (hB : ContDiffOn ℝ ∞ B V)
    (hUV : MapsTo f U V) (hc : ∀ y ∈ V, markedExteriorTwo B y = 0) :
    ∀ p ∈ U, markedExteriorTwo (markedTwoPullback f B) p = 0 := by
  intro p hp
  rw [markedTwoPullback_exterior_naturalOn hU hV hf hB hUV hp,hc _ (hUV hp)]
  rfl

end Cannas.ActualCoisotropicAffine
