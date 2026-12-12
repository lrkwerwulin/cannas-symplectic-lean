import CannasHarness.Chapter09NormalNativeSolver
import Mathlib.Analysis.Normed.Module.DoubleDual
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08RelativeSymplecticFrames
open Ch13RawTwoFormPairing Ch09NormalCoordinateSolver
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local instance dualNorm : NormedAddCommGroup (StrongDual ℝ W) := inferInstance
local instance dualSpace : NormedSpace ℝ (StrongDual ℝ W) := inferInstance
local instance bidualNorm : NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ W)) := inferInstance
local instance bidualSpace : NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ W)) := inferInstance

theorem finrank_strongDual : Module.finrank ℝ (StrongDual ℝ W)=Module.finrank ℝ W := by
  calc
    _ = Module.finrank ℝ (Module.Dual ℝ W) :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).finrank_eq.symm
    _ = Module.finrank ℝ W := Subspace.dual_finrank_eq

/-- Actual canonical double-dual evaluation, with no chosen basis or
supplied inverse witness. Finite dimension proves true invertibility. -/
def dualEvaluation : W≃L[ℝ]StrongDual ℝ (StrongDual ℝ W) :=
  ((NormedSpace.inclusionInDoubleDual ℝ W).toLinearMap.linearEquivOfInjective
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := W)).injective
    (by rw [finrank_strongDual,finrank_strongDual])).toContinuousLinearEquiv

theorem dualEvaluation_apply (u : W) (ξ : StrongDual ℝ W) : dualEvaluation u ξ=ξ u := rfl

theorem dualEvaluation_symm_apply (f : StrongDual ℝ (StrongDual ℝ W)) (ξ : StrongDual ℝ W) :
    ξ (dualEvaluation.symm f)=f ξ := by
  have h:=congrArg (fun z : StrongDual ℝ (StrongDual ℝ W)=>z ξ) (dualEvaluation.apply_symm_apply f)
  exact h

/-- The original canonical half-skew correction, read through actual
dual evaluation. For B inverse normal pairing, j=B+D A is Lagrangian. -/
def correction (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V) : StrongDual ℝ W→L[ℝ]W :=
  (1/2 : ℝ) • (dualEvaluation (W := W)).symm.toContinuousLinearMap.comp
    ((pair (twoFormFlat w) B).comp B)

def corrected (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V) :
    StrongDual ℝ W→L[ℝ]V := B+D.comp (correction w B)

def frameMap (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V) :
    (W×StrongDual ℝ W)→L[ℝ]V :=
  D.comp (ContinuousLinearMap.fst ℝ W (StrongDual ℝ W))+
    (corrected D w B).comp (ContinuousLinearMap.snd ℝ W (StrongDual ℝ W))

omit [FiniteDimensional ℝ V] in
theorem pair_skew (w : TwoForm V) (u v : V) :
    asBilinear w u v= -asBilinear w v u := by
  rw [asBilinear_apply,asBilinear_apply]
  exact twoForm_swap w u v

omit [FiniteDimensional ℝ V] in
theorem correction_eval (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V) (ξ η : StrongDual ℝ W) :
    η (correction w B ξ)=(1/2 : ℝ)*asBilinear w (B ξ) (B η) := by
  change η ((1/2 : ℝ) • dualEvaluation.symm ((pair (twoFormFlat w) B) (B ξ)))=_
  rw [map_smul,dualEvaluation_symm_apply]
  rfl

omit [FiniteDimensional ℝ V] in
theorem corrected_pair (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V)
    (hIso : ∀ u v : W,asBilinear w (D u) (D v)=0)
    (hPair : ∀ (ξ : StrongDual ℝ W) (u : W),asBilinear w (B ξ) (D u)=ξ u)
    (ξ : StrongDual ℝ W) (u : W) :
    asBilinear w (corrected D w B ξ) (D u)=ξ u := by
  change asBilinear w (B ξ+D (correction w B ξ)) (D u)=_
  rw [map_add,LinearMap.add_apply,hIso,hPair,add_zero]

omit [FiniteDimensional ℝ V] in
theorem corrected_isotropic (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V)
    (hIso : ∀ u v : W,asBilinear w (D u) (D v)=0)
    (hPair : ∀ (ξ : StrongDual ℝ W) (u : W),asBilinear w (B ξ) (D u)=ξ u)
    (ξ η : StrongDual ℝ W) :
    asBilinear w (corrected D w B ξ) (corrected D w B η)=0 := by
  change asBilinear w (B ξ+D (correction w B ξ)) (B η+D (correction w B η))=0
  simp only [map_add,LinearMap.add_apply]
  have h0:=hIso (correction w B ξ) (correction w B η)
  have h1:=hPair ξ (correction w B η)
  have h2 : asBilinear w (D (correction w B ξ)) (B η)= -η (correction w B ξ) :=
    (pair_skew w _ _).trans (congrArg Neg.neg (hPair η (correction w B ξ)))
  have h3:=correction_eval w B ξ η
  have h4:=correction_eval w B η ξ
  have h5:=pair_skew w (B η) (B ξ)
  change asBilinear w (B η) (B ξ)= -asBilinear w (B ξ) (B η) at h5
  linarith only [h0,h1,h2,h3,h4,h5]

omit [FiniteDimensional ℝ V] in
theorem frame_pair (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V)
    (hIso : ∀ u v : W,asBilinear w (D u) (D v)=0)
    (hPair : ∀ (ξ : StrongDual ℝ W) (u : W),asBilinear w (B ξ) (D u)=ξ u)
    (z z' : W×StrongDual ℝ W) :
    asBilinear w (frameMap D w B z) (frameMap D w B z')=z.2 z'.1-z'.2 z.1 := by
  change asBilinear w (D z.1+corrected D w B z.2) (D z'.1+corrected D w B z'.2)=_
  simp only [map_add,LinearMap.add_apply]
  have h0:=hIso z.1 z'.1
  have h1:=corrected_pair D w B hIso hPair z.2 z'.1
  have h2 : asBilinear w (D z.1) (corrected D w B z'.2)= -z'.2 z.1 :=
    (pair_skew w _ _).trans (congrArg Neg.neg (corrected_pair D w B hIso hPair z'.2 z.1))
  have h3:=corrected_isotropic D w B hIso hPair z.2 z'.2
  linarith only [h0,h1,h2,h3]

omit [FiniteDimensional ℝ V] in
theorem frame_injective (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V)
    (hD : Function.Injective D)
    (hIso : ∀ u v : W,asBilinear w (D u) (D v)=0)
    (hPair : ∀ (ξ : StrongDual ℝ W) (u : W),asBilinear w (B ξ) (D u)=ξ u) :
    Function.Injective (frameMap D w B) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro z hz
  change z=0
  change frameMap D w B z=0 at hz
  have hξ : z.2=0 := by
    ext u
    have h:=frame_pair D w B hIso hPair z (u,0)
    rw [hz] at h
    simpa only [map_zero,LinearMap.zero_apply,zero_apply,sub_zero] using h.symm
  have hU : z.1=0 := by
    apply hD
    have h : D z.1=0 := by
      change D z.1+corrected D w B z.2=0 at hz
      rwa [hξ,map_zero,add_zero] at hz
    exact h.trans D.map_zero.symm
  exact Prod.ext hU hξ

def frameEquiv (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V)
    (hD : Function.Injective D)
    (hIso : ∀ u v : W,asBilinear w (D u) (D v)=0)
    (hPair : ∀ (ξ : StrongDual ℝ W) (u : W),asBilinear w (B ξ) (D u)=ξ u)
    (hdim : Module.finrank ℝ V=2*Module.finrank ℝ W) :
    (W×StrongDual ℝ W)≃L[ℝ]V :=
  ((frameMap D w B).toLinearMap.linearEquivOfInjective (frame_injective D w B hD hIso hPair)
    (by rw [Module.finrank_prod,finrank_strongDual];omega)).toContinuousLinearEquiv

theorem frameEquiv_base (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V)
    (hD : Function.Injective D)
    (hIso : ∀ u v : W,asBilinear w (D u) (D v)=0)
    (hPair : ∀ (ξ : StrongDual ℝ W) (u : W),asBilinear w (B ξ) (D u)=ξ u)
    (hdim : Module.finrank ℝ V=2*Module.finrank ℝ W) (u : W) :
    frameEquiv D w B hD hIso hPair hdim (u,0)=D u := by
  change D u+corrected D w B 0=D u
  rw [map_zero,add_zero]

variable {D₀ H P : Type*} [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  [TopologicalSpace H] {I : ModelWithCorners ℝ D₀ H}
  [TopologicalSpace P] [ChartedSpace H P]

omit [FiniteDimensional ℝ V] in
/-- The canonical correction is genuinely smooth in actual fixed
native chart coefficients; smoothness is a proved formula, not the
assertion that a canonical choice must vary smoothly. -/
theorem correction_contMDiffAt {w : P→TwoForm V}
    {B : P→StrongDual ℝ W→L[ℝ]V} {p : P}
    (hw : ContMDiffAt I 𝓘(ℝ,TwoForm V) ∞ w p)
    (hB : ContMDiffAt I 𝓘(ℝ,StrongDual ℝ W→L[ℝ]V) ∞ B p) :
    ContMDiffAt I 𝓘(ℝ,StrongDual ℝ W→L[ℝ]W) ∞ (fun x=>correction (w x) (B x)) p := by
  have hF : ContDiff ℝ ∞ (twoFormFlat (E := V)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := TwoForm V)
      (F := V→L[ℝ]StrongDual ℝ V) (n := ∞) (twoFormFlat (E := V))
  have hFlat : ContMDiffAt I 𝓘(ℝ,V→L[ℝ]StrongDual ℝ V) ∞ (fun x=>twoFormFlat (w x)) p :=
    hF.contMDiff.contMDiffAt.comp p hw
  let C := (ContinuousLinearMap.compL ℝ (StrongDual ℝ W) V ℝ).flip
  have hC : ContDiff ℝ ∞ C := C.contDiff
  have hFlip : ContMDiffAt I
      𝓘(ℝ,(V→L[ℝ]ℝ)→L[ℝ]((StrongDual ℝ W)→L[ℝ]ℝ)) ∞ (fun x=>C (B x)) p :=
    hC.contMDiff.contMDiffAt.comp p hB
  have hPair := hFlip.clm_comp hFlat
  have hBB:=hPair.clm_comp hB
  have hInv : ContMDiffAt I 𝓘(ℝ,StrongDual ℝ (StrongDual ℝ W)→L[ℝ]W) ∞
      (fun _ : P=>(dualEvaluation (W := W)).symm.toContinuousLinearMap) p := contMDiffAt_const
  have hhalf : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ : P=>(1/2 : ℝ)) p := contMDiffAt_const
  exact hhalf.smul (hInv.clm_comp hBB)

omit [FiniteDimensional ℝ V] in
theorem frameMap_contMDiffAt {D : P→W→L[ℝ]V} {w : P→TwoForm V}
    {B : P→StrongDual ℝ W→L[ℝ]V} {p : P}
    (hD : ContMDiffAt I 𝓘(ℝ,W→L[ℝ]V) ∞ D p)
    (hw : ContMDiffAt I 𝓘(ℝ,TwoForm V) ∞ w p)
    (hB : ContMDiffAt I 𝓘(ℝ,StrongDual ℝ W→L[ℝ]V) ∞ B p) :
    ContMDiffAt I 𝓘(ℝ,(W×StrongDual ℝ W)→L[ℝ]V) ∞ (fun x=>frameMap (D x) (w x) (B x)) p :=
  (hD.clm_comp contMDiffAt_const).add
    ((hB.add (hD.clm_comp (correction_contMDiffAt hw hB))).clm_comp contMDiffAt_const)

#print axioms dualEvaluation_apply
#print axioms dualEvaluation_symm_apply
#print axioms correction_eval
#print axioms corrected_pair
#print axioms corrected_isotropic
#print axioms frame_pair
#print axioms frame_injective
#print axioms frameEquiv_base
#print axioms correction_contMDiffAt
#print axioms frameMap_contMDiffAt
end CannasHarness.Smooth.Ch08RelativeSymplecticFrames
