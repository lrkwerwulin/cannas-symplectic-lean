import CannasHarness.Chapter09OpenTangentTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09OpenNativeImmersion
section General
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold J ∞ X]

omit [IsManifold J ∞ X] in
/-- For an arbitrary native model, actual open-submanifold inclusion
has injective differential. A true smooth local inverse is constructed;
no derivative or local-diffeomorphism witness is supplied. -/
theorem subtype_mfderiv_injective (W : TopologicalSpace.Opens X) (p : W) :
    Function.Injective (mfderiv J J (Subtype.val : W→X) p) := by
  let g := Ch09OpenTangentTransport.liftAt W p
  have hg : ContMDiffAt J J ∞ g (p:X) := by
    apply (ContMDiffAt.subtypeVal_comp_iff W g (p:X)).mp
    exact contMDiffAt_id.congr_of_eventuallyEq
      (Ch09OpenTangentTransport.liftAt_value_eventually W p (p:X) p.property)
  have hv := (contMDiff_subtype_val (I := J) (U := W) (n := ∞)).mdifferentiableAt
    (x := p) (by simp)
  have hfun : g ∘ (Subtype.val : W→X)=(id : W→W) := by
    funext q
    dsimp only [Function.comp_apply,g,Ch09OpenTangentTransport.liftAt]
    split_ifs with h
    · rfl
    · exact False.elim (h q.property)
  have hchain := mfderiv_comp p (hg.mdifferentiableAt (by simp)) hv
  have hid : (mfderiv J J (g ∘ (Subtype.val : W→X)) p : E→L[ℝ]E)=
      ContinuousLinearMap.id ℝ E := by
    rw [hfun,mfderiv_id]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hd : (mfderiv J J g (p:X) : E→L[ℝ]E).comp
      (mfderiv J J (Subtype.val : W→X) p : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E :=
    hchain.symm.trans hid
  have hleft : Function.LeftInverse
      (show E→L[ℝ]E from mfderiv J J g (p:X))
      (show E→L[ℝ]E from mfderiv J J (Subtype.val : W→X) p) := by
    intro v
    exact congrArg (fun L : E→L[ℝ]E=>L v) hd
  exact hleft.injective

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
local notation "IF" => 𝓘(ℝ,F)

def prodSubtype (W : TopologicalSpace.Opens X) (z : Y×W) : Y×X := (z.1,(z.2:X))

omit [IsManifold J ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y] in
theorem prodSubtype_smooth (W : TopologicalSpace.Opens X) :
    ContMDiff ((IF).prod J) ((IF).prod J) ∞ (prodSubtype (Y := Y) W) :=
  contMDiff_fst.prodMk
    ((contMDiff_subtype_val (I := J) (U := W) (n := ∞)).comp contMDiff_snd)

omit [IsManifold J ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y] in
theorem prodSubtype_mfderiv_injective (W : TopologicalSpace.Opens X) (z : Y×W) :
    Function.Injective (mfderiv ((IF).prod J) ((IF).prod J) (prodSubtype (Y := Y) W) z) := by
  let L : E→L[ℝ]E := mfderiv J J (Subtype.val : W→X) z.2
  have hf : HasMFDerivAt ((IF).prod J) IF (Prod.fst : Y×W→Y) z
      (ContinuousLinearMap.fst ℝ F E) := hasMFDerivAt_fst z
  have hs : HasMFDerivAt ((IF).prod J) J (fun w : Y×W=>(w.2:X)) z
      (L.comp (ContinuousLinearMap.snd ℝ F E)) :=
    ((contMDiff_subtype_val (I := J) (U := W) (n := ∞)).mdifferentiableAt
      (x := z.2) (by simp)).hasMFDerivAt.comp z (hasMFDerivAt_snd z)
  have hd := (hf.prodMk hs).mfderiv
  change mfderiv ((IF).prod J) ((IF).prod J) (prodSubtype (Y := Y) W) z=_ at hd
  rw [hd]
  change Function.Injective (fun u : F×E=>(u.1,L u.2))
  intro u v huv
  change (u.1,L u.2)=(v.1,L v.2) at huv
  have hfst := congrArg (fun a : F×E=>a.1) huv
  have hsnd := congrArg (fun a : F×E=>a.2) huv
  exact Prod.ext hfst ((subtype_mfderiv_injective J W z.2) hsnd)
end General
#print axioms subtype_mfderiv_injective
#print axioms prodSubtype_smooth
#print axioms prodSubtype_mfderiv_injective
end CannasHarness.Smooth.Ch09OpenNativeImmersion
