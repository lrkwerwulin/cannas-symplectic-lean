import CannasHarness.Chapter28ActualSignedMoserCylinder
import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualCylinderMoserTransport

open CannasHarness.Smooth.Ch06CylinderCalculus
open CannasHarness.Chapter28ActualSignedMoserCylinder

variable {D E:Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => (ℝ×E)
local notation "Q" => (ℝ×D)
local notation "ιE" => ContinuousLinearMap.inr ℝ ℝ E
local notation "ιD" => ContinuousLinearMap.inr ℝ ℝ D
local notation "τD" => ContinuousLinearMap.fst ℝ ℝ D
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)
local notation "B₂" => (Q [⋀^Fin 2]→L[ℝ]ℝ)

/-- Actual chart cylinder map with literal time component. -/
def movingCylinder (f:Q→E) (z:Q) : P := (z.1,f z)

/-- True cylinder pulled back by the actual chart flow map. -/
def movingCylinderPullback (f:Q→E) (W:P→A₂) (α:E→A₁) (z:Q) : B₂ :=
  (actualSignedCylinder W α (movingCylinder f z)).compContinuousLinearMap
    (fderiv ℝ (movingCylinder f) z)

theorem movingCylinder_jet (f:Q→E) (z:Q) (hf:DifferentiableAt ℝ f z) :
    fderiv ℝ (movingCylinder f) z=(τD).prod (fderiv ℝ f z) :=
  ((τD).hasFDerivAt.prodMk hf.hasFDerivAt).fderiv

private theorem cons_add_first (A:P [⋀^Fin 3]→L[ℝ]ℝ) (u v:P) (w:Fin 2→P) :
    A (Fin.cons (u+v) w)=A (Fin.cons u w)+A (Fin.cons v w) := by
  let k (r:P) : Fin 3→P := Fin.cons r w
  have hh (r:P) : Function.update (k 0) (0:Fin 3) r=k r := by
    funext i
    refine Fin.cases ?_ (fun j↦?_) i
    · simp [k]
    · simp [k,Fin.succ_ne_zero]
  simpa only [hh,k] using A.map_update_add (k 0) 0 u v

/-- Vanishing vertical component of the physical pullback cylinder, when
the actual chart time derivative satisfies the negative contraction. -/
theorem movingCylinder_vertical_zero
    (f:Q→E) (W:P→A₂) (α:E→A₁) (t:ℝ) (x:D) (hf:DifferentiableAt ℝ f (t,x))
    (hI:∀u:E,W (t,f (t,x)) (Fin.cons (fderiv ℝ f (t,x) (1,0)) (fun _↦u))=
      -α (f (t,x)) (fun _↦u)) :
    cylinderVertical (movingCylinderPullback f W α) t x=0 := by
  ext v
  change (actualSignedCylinder W α (t,f (t,x)))
      ((fderiv ℝ (movingCylinder f) (t,x)) ∘ Fin.cons (1,0) (ιD ∘ v))=0
  have hv : ((fderiv ℝ (movingCylinder f) (t,x)) ∘ Fin.cons (1,0) (ιD ∘ v)) =
      Fin.cons ((1:ℝ),fderiv ℝ f (t,x) (1,0)) (fun _:Fin 1↦(0,fderiv ℝ f (t,x) (0,v 0))) := by
    rw [movingCylinder_jet f (t,x) hf]
    funext i
    fin_cases i <;> rfl
  rw [hv,actualSignedCylinder_eval,hI]
  simp

/-- Actual pure-spatial coefficient of the pulled-back cylinder. -/
theorem movingCylinder_horizontal_eval
    (f:Q→E) (W:P→A₂) (α:E→A₁) (t:ℝ) (x:D) (hf:DifferentiableAt ℝ f (t,x))
    (v:Fin 2→D) :
    cylinderHorizontal (movingCylinderPullback f W α) t x v =
      W (t,f (t,x)) (fun i:Fin 2↦fderiv ℝ f (t,x) (0,v i)) := by
  change actualSignedCylinder W α (t,f (t,x)) (fderiv ℝ (movingCylinder f) (t,x) ∘ (ιD ∘ v))=_
  have he : (fderiv ℝ (movingCylinder f) (t,x) ∘ (ιD ∘ v)) =
      ιE ∘ (fun i:Fin 2↦fderiv ℝ f (t,x) (0,v i)) := by
    rw [movingCylinder_jet f (t,x) hf]
    rfl
  rw [he]
  change cylinderHorizontal (actualSignedCylinder W α) t (f (t,x)) _=_
  rw [actualSignedCylinder_horizontal]

/-- Pointwise zero derivative of the genuine moving-chart spatial
pullback. The signed cylinder's mixed and spatial exterior components
are derived from the actual dα variation and closedness; then
naturality and the actual local ODE-germ contraction give zero after
pullback. No second variational equation is assumed. -/
theorem movingCylinderHorizontal_hasDerivAt_zero
    (f:Q→E) (W:P→A₂) (α:E→A₁) (t:ℝ) (x:D)
    (hf:ContDiffAt ℝ ∞ f (t,x))
    (hW:DifferentiableAt ℝ W (t,f (t,x))) (hα:DifferentiableAt ℝ α (f (t,x)))
    (hDt:HasDerivAt (fun s:ℝ↦W (s,f (t,x))) (extDeriv α (f (t,x))) t)
    (hClosed:extDeriv (fun y:E↦W (t,y)) (f (t,x))=0)
    (hNeg:∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f (t,y) ∧
      ∀u:E,W (t,f (t,y)) (Fin.cons (fderiv ℝ f (t,y) (1,0)) (fun _↦u))=
        -α (f (t,y)) (fun _↦u))
    (v:Fin 2→D) :
    HasDerivAt (fun s:ℝ↦cylinderHorizontal (movingCylinderPullback f W α) s x v) 0 t := by
  let A := movingCylinderPullback f W α
  let C := actualSignedCylinder W α
  let q : Q := (t,x)
  let g := movingCylinder f
  have hC : DifferentiableAt ℝ C (g q) := actualSignedCylinder_differentiableAt W α t (f q) hW hα
  have hg : ContDiffAt ℝ ∞ g q := contDiffAt_fst.prodMk hf
  have h₂ : (2:ℕ∞ω)≤∞ := by
    change ((2:ℕ∞):ℕ∞ω)≤((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have hGd : DifferentiableAt ℝ (fderiv ℝ g) q :=
    (hg.fderiv_right (m:=1) h₂).differentiableAt one_ne_zero
  have hCg : DifferentiableAt ℝ (C ∘ g) q := hC.comp q (hg.differentiableAt (by simp))
  have hD : DifferentiableAt ℝ A q :=
    (hCg.hasFDerivAt.continuousAlternatingMapCompContinuousLinearMap hGd.hasFDerivAt).differentiableAt
  have hV : cylinderVertical A t=ᶠ[𝓝 x] (fun _ : D↦(0:D [⋀^Fin 1]→L[ℝ]ℝ)) := by
    filter_upwards [hNeg] with y hy
    exact movingCylinder_vertical_zero f W α t y hy.1 hy.2
  have hDV : fderiv ℝ (cylinderVertical A t) x=0 := by
    rw [hV.fderiv_eq]
    exact (hasFDerivAt_const (𝕜:=ℝ) (0:D [⋀^Fin 1]→L[ℝ]ℝ) x).fderiv
  have hEV : extDeriv (cylinderVertical A t) x=0 := by
    change (alternatizeUncurryFinCLM ℝ D ℝ) (fderiv ℝ (cylinderVertical A t) x)=0
    rw [hDV,_root_.map_zero]
  have hExt := extDeriv_pullback hC (hg.of_le h₂) (by simp)
  let w : Fin 2→E := fun i↦fderiv ℝ f q (0,v i)
  let c : E := fderiv ℝ f q (1,0)
  have hArg : fderiv ℝ g q ∘ Fin.cons ((1:ℝ),(0:D)) (ιD ∘ v) =
      Fin.cons ((1:ℝ),c) (ιE ∘ w) := by
    rw [movingCylinder_jet f q (hf.differentiableAt (by simp))]
    funext i
    exact Fin.cases rfl (fun _↦rfl) i
  have hM : extDeriv A q (Fin.cons ((1:ℝ),(0:D)) (ιD ∘ v))=0 := by
    change extDeriv (fun y:Q↦(C (g y)).compContinuousLinearMap (fderiv ℝ g y))
      q (Fin.cons ((1:ℝ),(0:D)) (ιD ∘ v))=0
    rw [hExt]
    change extDeriv C (g q) (fderiv ℝ g q ∘ Fin.cons ((1:ℝ),(0:D)) (ιD ∘ v))=0
    rw [hArg]
    have hjc : ((1:ℝ),c)=(((1:ℝ),(0:E))+(0,c)) := by simp
    rw [hjc]
    rw [cons_add_first]
    have hMix : extDeriv C (g q) (Fin.cons ((1:ℝ),(0:E)) (ιE ∘ w))=0 :=
      actualSignedCylinder_mixed_exterior_zero W α t (f q) hW hα hDt w
    have hs : Fin.cons ((0:ℝ),c) (ιE ∘ w)=ιE ∘ Fin.cons c w := by
      funext i
      exact Fin.cases rfl (fun _↦rfl) i
    have hSp : extDeriv C (g q) (ιE ∘ Fin.cons c w)=0 := by
      have h := actualSignedCylinder_spatial_exterior W α t (f q) hW hα (Fin.cons c w)
      rw [hClosed] at h
      exact h
    rw [hMix,hs,hSp,zero_add]
  have hSplit := cylinder_extDeriv_split A t x hD
    ((differentiableAt_const (c:=(0:D [⋀^Fin 1]→L[ℝ]ℝ))).congr_of_eventuallyEq hV) v
  rw [hEV] at hSplit
  have he : deriv (fun s:ℝ↦cylinderHorizontal A s x v) t=0 := by
    simpa using hSplit.symm.trans hM
  let T : B₂→L[ℝ]ℝ :=
    (ContinuousAlternatingMap.apply ℝ D ℝ v).comp (compContinuousLinearMapCLM ιD)
  let j : ℝ→Q := fun s↦(s,x)
  have hj : DifferentiableAt ℝ j t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  have hTA : DifferentiableAt ℝ (T ∘ A) (j t) :=
    T.differentiableAt.comp q hD
  have hS : DifferentiableAt ℝ (fun s:ℝ↦T (A (s,x))) t := hTA.comp t hj
  exact hS.hasDerivAt.congr_deriv he

#print axioms movingCylinder_jet
#print axioms movingCylinder_vertical_zero
#print axioms movingCylinderHorizontal_hasDerivAt_zero
end CannasHarness.Chapter28ActualCylinderMoserTransport
