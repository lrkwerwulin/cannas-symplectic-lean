import CannasHarness.Chapter30MarkedRadialCore
import CannasHarness.Chapter30LocalEqualMeshIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Tactic.FinCases

/-! Actual signed differential identity on the fibrewise relative
radial strip. Both spatial slots have derivative diag(1,t), not tI.
The missing terms for mixed base/normal pairs are obtained from
closedness of the genuine native continuous alternating 2-tensor. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 620000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped ContDiff

variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "X" => (E × N)
local notation "A₁" => (X [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "A₃" => (X [⋀^Fin 3]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)

def markedCovToOne : Cov →L[ℝ] A₁ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
    Cov ≃ₗᵢ[ℝ] A₁).toContinuousLinearEquiv.toContinuousLinearMap

def markedExteriorOne (a : X → Cov) (p : X) : A₂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (markedCovToOne ∘ a) p)

def markedExteriorTwo (B : X → A₂) (p : X) : A₃ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ B p)

def markedOneDerivativePair (u v : X) : (X →L[ℝ] Cov) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ Cov u) -
    (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ Cov v)

@[simp] theorem markedOneDerivativePair_apply (u v : X) (D : X →L[ℝ] Cov) :
    markedOneDerivativePair u v D = D u v - D v u := rfl

theorem markedExteriorOne_on_slots {a : X → Cov} {p : X} {D : X →L[ℝ] Cov}
    (h : HasFDerivAt a D p) (u v : X) :
    markedExteriorOne a p ![u,v] = markedOneDerivativePair u v D := by
  rw [markedExteriorOne,(markedCovToOne.hasFDerivAt.comp p h).fderiv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  change (1 : ℤ) • D u v + (-1 : ℤ) • D v u = _
  simp only [one_zsmul,neg_zsmul,markedOneDerivativePair_apply,sub_eq_add_neg]

def markedTwoContract : A₂ →L[ℝ] (X →L[ℝ] Cov) :=
  let C : A₂ →ₗᵢ[ℝ] (X →L[ℝ] A₁) := ContinuousAlternatingMap.curryLeftLI
  (ContinuousLinearMap.compL ℝ X A₁ Cov
      (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
        Cov ≃ₗᵢ[ℝ] A₁).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    C.toContinuousLinearMap

@[simp] theorem markedTwoContract_apply (B : A₂) (u v : X) :
    markedTwoContract B u v = B ![u,v] := by
  change B (Matrix.vecCons u (fun _ : Fin 1 => v)) = _
  apply congrArg (fun q : Fin 2 → X => B q)
  funext i
  fin_cases i <;> rfl

theorem markedTwo_slotsSwap (B : A₂) (u v : X) :
    B ![v,u] = -B ![u,v] := by
  have he : (![u,v] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![v,u] := by
    funext j
    fin_cases j <;> rfl
  have h := B.toAlternatingMap.map_swap ![u,v] (show (0 : Fin 2) ≠ 1 by decide)
  rw [he] at h
  exact h

theorem markedExteriorTwo_cyclic (B : X → A₂) (p u a v : X)
    (h : markedExteriorTwo B p = 0) :
    fderiv ℝ B p u ![a,v] - fderiv ℝ B p v ![a,u] = fderiv ℝ B p a ![u,v] := by
  have h0 : Fin.removeNth (0 : Fin 3) ![u,a,v] = ![a,v] := by
    funext j
    fin_cases j <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) ![u,a,v] = ![u,v] := by
    funext j
    fin_cases j <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) ![u,a,v] = ![u,a] := by
    funext j
    fin_cases j <;> rfl
  have hE := congrArg (fun C : A₃ => C ![u,a,v]) h
  rw [markedExteriorTwo,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_three,h0,h1,h2] at hE
  change (1 : ℤ) • fderiv ℝ B p u ![a,v] +
    (-1 : ℤ) • fderiv ℝ B p a ![u,v] + (1 : ℤ) • fderiv ℝ B p v ![u,a] = 0 at hE
  simp only [one_zsmul,neg_zsmul] at hE
  rw [markedTwo_slotsSwap (fderiv ℝ B p v) a u] at hE
  linarith only [hE]

def markedRadialIntegrand (B : X → A₂) (z : X × ℝ) : Cov :=
  (markedTwoContract (B (markedRadial z)) (markedVertical z.1)).comp (markedRadialLinear z.2)

theorem markedRadialIntegrand_apply (B : X → A₂) (z : X × ℝ) (v : X) :
    markedRadialIntegrand B z v = B (markedRadial z) ![markedVertical z.1,markedRadialLinear z.2 v] := by
  rw [markedRadialIntegrand,ContinuousLinearMap.comp_apply,markedTwoContract_apply]

theorem markedRadialIntegrand_smooth {O : Set X} {B : X → A₂}
    (hB : ContDiffOn ℝ ∞ B O) :
    ContDiffOn ℝ ∞ (markedRadialIntegrand B) (markedRadialStrip O) := by
  let S := markedRadialStrip O
  let L : A₂ →L[ℝ] X →L[ℝ] Cov := markedTwoContract
  let Q : X →L[ℝ] X := markedVertical
  have hΩ : ContDiffOn ℝ ∞ (fun z : X × ℝ => B (markedRadial z)) S :=
    hB.comp (markedRadial_contDiff (E := E) (N := N)).contDiffOn (fun z hz => hz)
  have hLC : ContDiff ℝ ∞ (fun a : A₂ => L a) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := A₂) (F := X →L[ℝ] Cov) L
  have hL : ContDiffOn ℝ ∞ (fun z : X × ℝ => L (B (markedRadial z))) S :=
    hLC.fun_comp_contDiffOn hΩ
  have hQ : ContDiff ℝ ∞ (fun z : X × ℝ => Q z.1) :=
    Q.contDiff.comp contDiff_fst
  have hJ : ContDiff ℝ ∞ (fun z : X × ℝ => (markedRadialLinear z.2 : X →L[ℝ] X)) :=
    (markedRadialLinear_contDiff (E := E) (N := N)).comp contDiff_snd
  have hV : ContDiffOn ℝ ∞ (fun z : X × ℝ => L (B (markedRadial z)) (Q z.1)) S :=
    hL.clm_apply hQ.contDiffOn
  exact hV.clm_comp hJ.contDiffOn

theorem markedRadial_spatial_slot_derivative {B : X → A₂} {p : X} {t : ℝ}
    (hB : DifferentiableAt ℝ B (markedRadial (p,t))) (u v : X) :
    fderiv ℝ (fun q => markedRadialIntegrand B (q,t)) p u v =
      B (markedRadial (p,t)) ![markedVertical u,markedRadialLinear t v] +
      fderiv ℝ B (markedRadial (p,t)) (markedRadialLinear t u)
        ![markedVertical p,markedRadialLinear t v] := by
  let J : X →L[ℝ] X := markedRadialLinear t
  let C : Cov →L[ℝ] Cov := (ContinuousLinearMap.compL ℝ X X ℝ).flip J
  have hR : HasFDerivAt (fun q : X => markedRadial (q,t)) J p := by
    simp only [markedRadial_eq_linear]
    exact J.hasFDerivAt
  have hBR := hB.hasFDerivAt.comp p hR
  have hL : HasFDerivAt (fun a : A₂ => (markedTwoContract (E := E) (N := N)) a)
      markedTwoContract (B (markedRadial (p,t))) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := A₂) (F := X →L[ℝ] Cov) markedTwoContract
  have hC : HasFDerivAt (fun q : X => markedTwoContract (B (markedRadial (q,t))))
      (markedTwoContract.comp ((fderiv ℝ B (markedRadial (p,t))).comp J)) p :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := X) (F := A₂) (G := X →L[ℝ] Cov)
      (f := fun q => B (markedRadial (q,t))) (g := fun a => markedTwoContract a) p hL hBR
  have hA := hC.clm_apply (markedVertical.hasFDerivAt (x := p))
  have hC' := C.hasFDerivAt.comp p hA
  change fderiv ℝ (⇑C ∘ fun q : X => markedTwoContract (B (markedRadial (q,t))) (markedVertical q)) p u v = _
  rw [hC'.fderiv]
  simp only [C,J,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply,add_apply,markedTwoContract_apply]

def markedRadialEndpoint (B : X → A₂) (p u v : X) (t : ℝ) : ℝ :=
  B (markedRadial (p,t)) ![markedRadialLinear t u,markedRadialLinear t v]

private theorem markedRadialLinear_hasDerivAt (u : X) (t : ℝ) :
    HasDerivAt (fun s => markedRadialLinear s u) (markedVertical u) t := by
  simpa only [markedRadial_eq_linear] using markedRadial_hasDerivAt u t

theorem markedRadial_endpoint_has_signed_time_derivative {O : Set X} (hO : IsOpen O)
    {B : X → A₂} (hB : ContDiffOn ℝ ∞ B O) {p : X} {t : ℝ}
    (hpt : (p,t) ∈ markedRadialStrip O) (hclosed : markedExteriorTwo B (markedRadial (p,t)) = 0)
    (u v : X) :
    HasDerivAt (markedRadialEndpoint B p u v)
      (markedOneDerivativePair u v (jointMeshSpatialDerivative (markedRadialIntegrand B) (p,t))) t := by
  have hd : DifferentiableAt ℝ B (markedRadial (p,t)) :=
    ((hB _ hpt).contDiffAt (hO.mem_nhds hpt)).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ (markedRadialIntegrand B) (p,t) :=
    (((markedRadialIntegrand_smooth hB) _ hpt).contDiffAt
      ((markedRadialStrip_isOpen hO).mem_nhds hpt)).differentiableAt (by simp)
  have hJ := actual_spatial_slice_hasFDerivAt hF
  have hBR := hd.hasFDerivAt.comp_hasDerivAt t (markedRadial_hasDerivAt p t)
  have hL : HasFDerivAt (fun a : A₂ => (markedTwoContract (E := E) (N := N)) a)
      markedTwoContract (B (markedRadial (p,t))) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := A₂) (F := X →L[ℝ] Cov) markedTwoContract
  have hC : HasDerivAt (fun r => markedTwoContract (B (markedRadial (p,r))))
      (markedTwoContract (fderiv ℝ B (markedRadial (p,t)) (markedVertical p))) t :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := A₂) (E := X →L[ℝ] Cov)
      (f := fun r => B (markedRadial (p,r))) (l := fun a => markedTwoContract a) t hL hBR
  have hR := (hC.clm_apply (markedRadialLinear_hasDerivAt u t)).clm_apply
    (markedRadialLinear_hasDerivAt v t)
  simp only [add_apply,markedTwoContract_apply] at hR
  have hh : markedOneDerivativePair u v (jointMeshSpatialDerivative (markedRadialIntegrand B) (p,t)) =
      fderiv ℝ B (markedRadial (p,t)) (markedVertical p)
        ![markedRadialLinear t u,markedRadialLinear t v] +
      B (markedRadial (p,t)) ![markedVertical u,markedRadialLinear t v] +
      B (markedRadial (p,t)) ![markedRadialLinear t u,markedVertical v] := by
    have h₁ := markedRadial_spatial_slot_derivative (B := B) (p := p) (t := t) hd u v
    have h₂ := markedRadial_spatial_slot_derivative (B := B) (p := p) (t := t) hd v u
    rw [markedOneDerivativePair_apply,← hJ.fderiv,h₁,h₂]
    rw [markedTwo_slotsSwap (B (markedRadial (p,t))) (markedRadialLinear t u) (markedVertical v)]
    have hcy := markedExteriorTwo_cyclic B (markedRadial (p,t)) (markedRadialLinear t u)
      (markedVertical p) (markedRadialLinear t v) hclosed
    linarith only [hcy]
  rw [hh]
  exact hR

end Cannas.ActualCoisotropicAffine
