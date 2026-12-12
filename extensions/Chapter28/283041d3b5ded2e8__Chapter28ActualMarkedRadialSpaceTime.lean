import CannasHarness.Chapter28ActualInvariantConvexTubeCore
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedRadialSpaceTime
open CannasHarness.Chapter28ActualInvariantConvexTubeCore

section Flow
variable {W L : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The genuine radial map on the original compact-complement
coordinate and the actual transverse normed coordinate. -/
def actualMarkedRadial (q : ℝ×(L×W)) : L×W := (q.2.1,q.1•q.2.2)

/-- The genuine open spacetime where both the original point and its
transverse radial image lie in the actual chosen open set. -/
def actualMarkedRadialSpaceTime (A : Set W) : Set (ℝ×(L×W)) :=
  {q|q.2.2∈A ∧ q.1•q.2.2∈A}

theorem actualMarkedRadial_zero_time (q : L×W) :
    actualMarkedRadial (0,q)=(q.1,0) := by
  simp [actualMarkedRadial]

theorem actualMarkedRadial_one_time (q : L×W) :
    actualMarkedRadial (1,q)=q := by
  cases q
  simp [actualMarkedRadial]

theorem actualMarkedRadial_zero_orbit (t : ℝ) (l : L) :
    actualMarkedRadial (W:=W) (t,(l,0))=(l,0) := by
  simp [actualMarkedRadial]

variable [TopologicalSpace L]

theorem actualMarkedRadialSpaceTime_isOpen (A : Set W) (hA : IsOpen A) :
    IsOpen (actualMarkedRadialSpaceTime (L:=L) A) := by
  have h₁ : Continuous (fun q : ℝ×(L×W)↦q.2.2) := continuous_snd.comp continuous_snd
  have h₂ : Continuous (fun q : ℝ×(L×W)↦q.1•q.2.2) := continuous_fst.smul h₁
  exact (hA.preimage h₁).inter (hA.preimage h₂)

omit [TopologicalSpace L] in
theorem actualMarkedRadialSpaceTime_contains_closed_strip
    (A : Set W) (hA : Convex ℝ A) (hz : (0:W)∈A) :
    (Icc (0:ℝ) 1)×ˢ((univ:Set L)×ˢA)⊆actualMarkedRadialSpaceTime A := by
  rintro ⟨t,l,w⟩ ⟨ht,_,hw⟩
  refine ⟨hw,?_⟩
  simpa using (hA hz hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1:ℝ) t))

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D L]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IW" => 𝓘(ℝ,W)
local notation "IL" => 𝓘(ℝ,D)
local notation "IP" => (𝓘(ℝ,D).prod 𝓘(ℝ,W))

/-- Genuine native joint smoothness on the entire scalar/product
ambient space. The spacetime restriction therefore has actual
open-domain smoothness, not only separate time/spatial regularity. -/
theorem actualMarkedRadial_contMDiff :
    ContMDiff ((IR).prod IP) IP ∞ (actualMarkedRadial (L:=L) (W:=W)) := by
  have hS : ContDiff ℝ ∞ (fun q : ℝ×W↦q.1•q.2) := contDiff_fst.smul contDiff_snd
  exact (contMDiff_fst.comp contMDiff_snd).prodMk
    (hS.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))

/-- Exact ordinary time derivative in the original native product,
with zero angular component and the literal point w in the second. -/
theorem actualMarkedRadial_time_derivative (t : ℝ)(q : L×W) :
    let A : ℝ→L[ℝ](D×W) := mfderiv IR IP (fun s : ℝ↦actualMarkedRadial (s,q)) t
    A 1=(0,q.2) := by
  let L₀ : ℝ→L[ℝ]W := ContinuousLinearMap.toSpanSingleton ℝ q.2
  have hw : HasMFDerivAt IR IW (fun s : ℝ↦s•q.2) t L₀ := L₀.hasFDerivAt.hasMFDerivAt
  have hg : HasMFDerivAt IR IL (fun _ : ℝ↦q.1) t (0:ℝ→L[ℝ]D) := hasMFDerivAt_const q.1 t
  have h := hg.prodMk hw
  let A : ℝ→L[ℝ](D×W) := mfderiv IR IP (fun s : ℝ↦actualMarkedRadial (s,q)) t
  have e : A=(0:ℝ→L[ℝ]D).prod L₀ := h.mfderiv
  exact (congrArg (fun B : ℝ→L[ℝ](D×W)↦B 1) e).trans (by
    change ((0:ℝ→L[ℝ]D) 1,(1:ℝ)•q.2)=(0,q.2)
    exact Prod.ext (zero_apply _) (one_smul ℝ q.2))

end Flow

section Equivariance
variable {E L G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [Mul L]
  (R : G→* (E≃L[ℝ]E))(W : Submodule ℝ E)(hW : ∀ (g : G)(w : W),R g w.val∈W)

/-- The literal product change under the original full stabilizer
representation and the actual complementary left translation. -/
def actualMarkedLinearProductAction (g : G)(l : L)(q : L×W) : L×W :=
  letI := actualLinearTransverseAction R W hW
  (l*q.1,g•q.2)

/-- Radial contraction commutes with the actual BOTH-factor actions,
at all real times, preserving the literal marked complement. -/
theorem actualMarkedRadial_equivariant (g : G)(l : L)(t : ℝ)(q : L×W) :
    actualMarkedRadial (t,actualMarkedLinearProductAction R W hW g l q)=
      actualMarkedLinearProductAction R W hW g l (actualMarkedRadial (t,q)) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change t•R g q.2.val=R g (t•q.2.val)
    exact (map_smul (R g) t q.2.val).symm

/-- The whole genuine open spacetime carrier is invariant, not merely
the true zero orbit or the closed unit time strip. -/
theorem actualMarkedRadialSpaceTime_equivariant
    (A : Set W)
    (hA : letI := actualLinearTransverseAction R W hW
      ∀ (g : G)(w : W),g•w∈A ↔ w∈A)
    (g : G)(l : L)(t : ℝ)(q : L×W) :
    (t,actualMarkedLinearProductAction R W hW g l q)∈actualMarkedRadialSpaceTime A ↔
      (t,q)∈actualMarkedRadialSpaceTime A := by
  letI := actualLinearTransverseAction R W hW
  have hm : t•(g•q.2) = g•(t•q.2) := by
    apply Subtype.ext
    change t•R g q.2.val=R g (t•q.2.val)
    exact (map_smul (R g) t q.2.val).symm
  change (g•q.2∈A ∧ t•(g•q.2)∈A) ↔ (q.2∈A ∧ t•q.2∈A)
  rw [hm,hA,hA]

end Equivariance
end CannasHarness.Chapter28ActualMarkedRadialSpaceTime
