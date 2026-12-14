import CannasHarness.Chapter30ActualJointOrbitProductTopology
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-! The topological product is now on the literal original levels
and the original moment band. The actual equivariant band
homeomorphism is a real, explicitly retained input. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology

variable {G M F : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup F]

/-- Use the original point set and the restriction of its given action. -/
def bookMomentLevelAction (μ : M → F) (hInv : ∀ (g : G) x, μ (g • x) = μ x)
    (c : F) : SubMulAction G M where
  carrier := {x | μ x = c}
  smul_mem' := by
    intro g x hx
    exact (hInv g x).trans hx

def bookMomentBandAction (μ : M → F) (hInv : ∀ (g : G) x, μ (g • x) = μ x)
    (c : F) (r : ℝ) : SubMulAction G M where
  carrier := μ ⁻¹' Metric.ball c r
  smul_mem' := by
    intro g x hx
    change μ (g • x) ∈ Metric.ball c r
    rw [hInv]
    exact hx

abbrev BookMomentBall (F : Type*) [NormedAddCommGroup F] (r : ℝ) :=
  ↥(Metric.ball (0 : F) r)

variable {μ : M → F} {hInv : ∀ (g : G) x, μ (g • x) = μ x} {c : F} {r : ℝ}
local notation "L" => (bookMomentLevelAction μ hInv c)
local notation "U" => (bookMomentBandAction μ hInv c r)
local notation "B" => (BookMomentBall F r)

/-- This is input data, supplied for example by the prior genuine
regular-band diffeomorphism. No band existence is asserted here. -/
structure BookActualMomentBandHomeo
    (μ : M → F) (hInv : ∀ (g : G) x, μ (g • x) = μ x) (c : F) (r : ℝ) where
  positive_radius : 0 < r
  physical : (bookMomentLevelAction μ hInv c × BookMomentBall F r) ≃ₜ
    bookMomentBandAction μ hInv c r
  clock : ∀ z (t : BookMomentBall F r), μ (physical (z,t)).val = c+(t:F)
  equivariant : ∀ (g : G) z t, physical (g • z,t) = g • physical (z,t)

theorem book_moment_subAction_continuousConstSMul
    [ContinuousConstSMul G M] (S : SubMulAction G M) :
    ContinuousConstSMul G S where
  continuous_const_smul g :=
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk
      (fun q : S => S.smul_mem' g q.property)

/-- The original moment map descends to the literal band orbit
quotient, with no hypothetical projection atlas. -/
def bookPhysicalBandOrbitMoment : BookBandOrbitQuotient G U → F :=
  Quotient.lift (fun p : U => μ p.val) (by
    intro x y h
    obtain ⟨g,hg⟩ := h
    exact (congrArg (fun x : U => μ x.val) hg).symm.trans (hInv g y.val))

omit [TopologicalSpace M] in
theorem book_physical_band_orbit_moment_rep (x : U) :
    bookPhysicalBandOrbitMoment (bookBandOrbitClass G x) = μ x.val := rfl

theorem book_physical_band_orbit_moment_continuous (hμ : Continuous μ) :
    Continuous (bookPhysicalBandOrbitMoment (μ:=μ) (hInv:=hInv) (c:=c) (r:=r)) :=
  (isQuotientMap_quotient_mk' (s:=MulAction.orbitRel G U)).continuous_iff.mpr
    (hμ.comp continuous_subtype_val)

section Product
variable [ContinuousConstSMul G M] (P : BookActualMomentBandHomeo μ hInv c r)

/-- Joint product topology on the literal band orbit quotient. -/
def bookActualMomentBandOrbitProduct :
    BookBandOrbitQuotient G U ≃ₜ (BookBandOrbitQuotient G L × B) := by
  letI := book_moment_subAction_continuousConstSMul L
  exact bookOrbitBandProductHomeomorph P.physical P.equivariant

theorem book_actual_moment_band_product_repr (z : L) (t : B) :
    bookActualMomentBandOrbitProduct P (bookBandOrbitClass G (P.physical (z,t))) =
      (bookBandOrbitClass G z,t) := by
  letI := book_moment_subAction_continuousConstSMul L
  change bookOrbitBandProductHomeomorph P.physical P.equivariant
    (bookBandOrbitClass G (P.physical (z,t))) = _
  rw [book_orbit_band_product_homeomorph_readout]
  unfold bookOrbitBandReadout
  rw [Homeomorph.symm_apply_apply]

/-- Physical moment values, not merely an abstract clock, are
identified by the joint quotient homeomorphism. -/
theorem book_actual_moment_band_product_clock (x : BookBandOrbitQuotient G U) :
    bookPhysicalBandOrbitMoment x = c+((bookActualMomentBandOrbitProduct P x).2 : F) := by
  refine Quotient.inductionOn' x (fun u => ?_)
  let q := P.physical.symm u
  have hEq : P.physical q = u := P.physical.apply_symm_apply u
  have hR := book_actual_moment_band_product_repr P q.1 q.2
  have hR' : bookActualMomentBandOrbitProduct P (bookBandOrbitClass G u) =
      (bookBandOrbitClass G q.1,q.2) := hEq ▸ hR
  have hClock := P.clock q.1 q.2
  have hClock' : μ u.val = c+(q.2:F) := hEq ▸ hClock
  change μ u.val = c + ((bookActualMomentBandOrbitProduct P (bookBandOrbitClass G u)).2 : F)
  rw [hR']
  exact hClock'

theorem book_actual_moment_band_product_fibre_iff
    (x : BookBandOrbitQuotient G U) (t : B) :
    bookPhysicalBandOrbitMoment x = c+(t:F) ↔ (bookActualMomentBandOrbitProduct P x).2 = t := by
  rw [book_actual_moment_band_product_clock P]
  constructor
  · intro h
    exact Subtype.ext (add_left_cancel h)
  · intro h
    exact congrArg (fun a : B => c+(a:F)) h

end Product

end Cannas.ActualBookNearbyFree
