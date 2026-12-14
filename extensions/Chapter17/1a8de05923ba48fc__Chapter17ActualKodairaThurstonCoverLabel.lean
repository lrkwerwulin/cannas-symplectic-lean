import CannasHarness.Chapter17ActualKodairaThurstonCover
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.PathConnected

/-! An actual map preserving the original orbit projection has a unique
deck label at every point. Continuity puts the image of a sufficiently
small neighborhood in the actual translated sheet of that label. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktPhase_isConnected : ConnectedSpace Phase := inferInstance

/-- The genuine pointwise label determined by the original printed group,
using the actual orbit projection and the free action. -/
def ktProjectionPreservingLabel (f : Phase → Phase)
    (h : ∀ x, ktProjection (f x) = ktProjection x) (x : Phase) : PrintedGamma :=
  Classical.choose ((ktProjection_eq_iff_exists_smul x (f x)).1 (h x).symm)

theorem ktProjectionPreservingLabel_apply (f : Phase → Phase)
    (h : ∀ x, ktProjection (f x) = ktProjection x) (x : Phase) :
    ktProjectionPreservingLabel f h x • x = f x :=
  Classical.choose_spec ((ktProjection_eq_iff_exists_smul x (f x)).1 (h x).symm)

theorem ktProjectionPreservingLabel_unique (f : Phase → Phase)
    (h : ∀ x, ktProjection (f x) = ktProjection x) (x : Phase) (γ : PrintedGamma)
    (hγ : γ • x = f x) : γ = ktProjectionPreservingLabel f h x :=
  IsCancelSMul.right_cancel γ (ktProjectionPreservingLabel f h x) x
    (hγ.trans (ktProjectionPreservingLabel_apply f h x).symm)

/-- The open set witnessing local constancy is the intersection of the
original covering cube with the inverse image of its true translated sheet. -/
theorem ktProjectionPreservingLabel_locallyConstant (f : Phase → Phase) (hc : Continuous f)
    (h : ∀ x, ktProjection (f x) = ktProjection x) :
    IsLocallyConstant (ktProjectionPreservingLabel f h) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  let γ := ktProjectionPreservingLabel f h x
  let U := ktLocalCube x
  let V := U ∩ f ⁻¹' ((γ • ·) '' U)
  have hU : IsOpen U := ktLocalCube_isOpen x
  have hxU : x ∈ U := ktLocalCube_self x
  have hsheet : IsOpen ((γ • ·) '' U) := isOpenMap_smul γ U hU
  refine ⟨V,hU.inter (hsheet.preimage hc),⟨hxU,x,hxU,ktProjectionPreservingLabel_apply f h x⟩,?_⟩
  intro z hz
  obtain ⟨w,hw,hwf⟩ := hz.2
  have hp : ktProjection w = ktProjection z :=
    (ktProjection_smul γ w).symm.trans ((congrArg ktProjection hwf).trans (h z))
  have hwz : w = z := ktProjection_injOn_cube x hw hz.1 hp
  subst w
  exact (ktProjectionPreservingLabel_unique f h z γ hwf).symm

/-- A continuous self-map over the literal projection is one single
original transformation, even before assuming it is a homeomorphism. -/
theorem ktContinuousProjectionPreserving_existsUnique (f : Phase → Phase) (hc : Continuous f)
    (h : ∀ x, ktProjection (f x) = ktProjection x) :
    ∃! γ : PrintedGamma, ∀ x : Phase, f x = γ • x := by
  letI : ConnectedSpace Phase := ktPhase_isConnected
  let γ := ktProjectionPreservingLabel f h (0 : Phase)
  have hLoc := ktProjectionPreservingLabel_locallyConstant f hc h
  refine ⟨γ,?_,?_⟩
  · intro z
    exact (ktProjectionPreservingLabel_apply f h z).symm.trans
      (congrArg (fun δ : PrintedGamma => δ • z) (hLoc.apply_eq_of_preconnectedSpace z 0))
  · intro δ hδ
    exact ktProjectionPreservingLabel_unique f h 0 δ (hδ 0).symm

/-- Uniqueness from any specified point of the original covering. -/
theorem ktContinuousProjectionPreserving_eq_of_point (f g : Phase → Phase)
    (hf : Continuous f) (hg : Continuous g)
    (hfp : ∀ x, ktProjection (f x) = ktProjection x)
    (hgp : ∀ x, ktProjection (g x) = ktProjection x)
    (x : Phase) (he : f x = g x) : f = g := by
  obtain ⟨γ,hγ,_⟩ := ktContinuousProjectionPreserving_existsUnique f hf hfp
  obtain ⟨η,hη,_⟩ := ktContinuousProjectionPreserving_existsUnique g hg hgp
  have h : γ = η := IsCancelSMul.right_cancel γ η x ((hγ x).symm.trans (he.trans (hη x)))
  exact funext fun y =>
    (hγ y).trans ((congrArg (fun δ : PrintedGamma => δ • y) h).trans (hη y).symm)

#print axioms ktPhase_isConnected
#print axioms ktProjectionPreservingLabel_apply
#print axioms ktProjectionPreservingLabel_unique
#print axioms ktProjectionPreservingLabel_locallyConstant
#print axioms ktContinuousProjectionPreserving_existsUnique
#print axioms ktContinuousProjectionPreserving_eq_of_point

end CannasHarness.Ch17ActualKodairaThurston
