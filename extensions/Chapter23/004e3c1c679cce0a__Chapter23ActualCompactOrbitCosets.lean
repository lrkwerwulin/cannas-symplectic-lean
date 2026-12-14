import CannasHarness.Chapter22ActualStabilizerConjugacy
import Mathlib.Topology.Algebra.Group.Quotient

/-! The topological part of the nonfree compact-orbit exercise, §23.2,
p.143. The target is the actual orbit as a subspace of M. No smooth
homogeneous-space model or embedded-manifold conclusion is presumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch22OrbitStabilizer
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M)

theorem orbit_map_continuous (p : M) : Continuous (fun g => ψ.action g p) :=
  (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous

theorem stabilizer_isClosed [T2Space M] (p : M) : IsClosed (ψ.stabilizer p : Set G) :=
  isClosed_singleton.preimage (orbit_map_continuous ψ p)

def cosetOrbitEquiv (p : M) : (G ⧸ ψ.stabilizer p) ≃ ψ.orbit p := by
  letI := asMulAction ψ
  exact (MulAction.orbitEquivQuotientStabilizer G p).symm

theorem cosetOrbitEquiv_apply_mk (p : M) (g : G) :
    (cosetOrbitEquiv ψ p (QuotientGroup.mk g)).val = ψ.action g p := rfl

theorem cosetOrbitEquiv_continuous (p : M) : Continuous (cosetOrbitEquiv ψ p) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  have h : ((cosetOrbitEquiv ψ p : (G ⧸ ψ.stabilizer p) → ψ.orbit p) ∘ QuotientGroup.mk) =
      fun g => (⟨ψ.action g p,⟨g,rfl⟩⟩ : ψ.orbit p) := by
    funext g
    exact Subtype.ext (cosetOrbitEquiv_apply_mk ψ p g)
  rw [h]
  exact (orbit_map_continuous ψ p).subtype_mk _

variable [CompactSpace G] [T2Space M]

/-- The actual left-coset space by the entire (not necessarily normal)
stabilizer is homeomorphic onto the actual orbit. -/
def compactOrbitHomeomorph (p : M) : (G ⧸ ψ.stabilizer p) ≃ₜ ψ.orbit p :=
  (cosetOrbitEquiv ψ p).toHomeomorphOfContinuousClosed (cosetOrbitEquiv_continuous ψ p)
    (cosetOrbitEquiv_continuous ψ p).isClosedMap

theorem compactOrbitHomeomorph_apply_mk (p : M) (g : G) :
    (compactOrbitHomeomorph ψ p (QuotientGroup.mk g)).val = ψ.action g p := rfl

theorem compactOrbitHomeomorph_equivariant (p : M) (g : G) (u : G ⧸ ψ.stabilizer p) :
    (compactOrbitHomeomorph ψ p (g • u)).val =
      ψ.action g (compactOrbitHomeomorph ψ p u).val := by
  induction u using Quotient.inductionOn' with
  | h h =>
    change (compactOrbitHomeomorph ψ p (g • QuotientGroup.mk h)).val =
      ψ.action g (compactOrbitHomeomorph ψ p (QuotientGroup.mk h)).val
    rw [MulAction.Quotient.smul_mk,compactOrbitHomeomorph_apply_mk,
      compactOrbitHomeomorph_apply_mk]
    exact ψ.mul g h p

omit [T2Space M] in
theorem compact_actual_orbit (p : M) : IsCompact (ψ.orbit p) :=
  isCompact_range (orbit_map_continuous ψ p)

theorem closed_actual_orbit (p : M) : IsClosed (ψ.orbit p) :=
  (compact_actual_orbit ψ p).isClosed

omit [CompactSpace G] [T2Space M] in
theorem same_actual_orbit (p : M) (g : G) : ψ.orbit p = ψ.orbit (ψ.action g p) := by
  ext x
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨h*g⁻¹,?_⟩
    change ψ.action (h*g⁻¹) (ψ.action g p) = ψ.action h p
    rw [← ψ.mul,mul_assoc,inv_mul_cancel,mul_one]
  · rintro ⟨h,rfl⟩
    exact ⟨h*g,ψ.mul _ _ _⟩

/-- In the same ambient orbit, changing the base point from p to g·p
changes the left-coset representative by right multiplication with g⁻¹. -/
def compactOrbitCosetChange (p : M) (g : G) :
    (G ⧸ ψ.stabilizer p) ≃ₜ (G ⧸ ψ.stabilizer (ψ.action g p)) :=
  (compactOrbitHomeomorph ψ p).trans ((Homeomorph.setCongr (same_actual_orbit ψ p g)).trans
    (compactOrbitHomeomorph ψ (ψ.action g p)).symm)

theorem compactOrbitCosetChange_mk (p : M) (g h : G) :
    compactOrbitCosetChange ψ p g (QuotientGroup.mk h) = QuotientGroup.mk (h*g⁻¹) := by
  let q := ψ.action g p
  apply (compactOrbitHomeomorph ψ q).injective
  apply Subtype.ext
  have hh : ψ.action (h*g⁻¹) q = ψ.action h p := by
    dsimp [q]
    rw [← ψ.mul,mul_assoc,inv_mul_cancel,mul_one]
  change _ = (compactOrbitHomeomorph ψ q (QuotientGroup.mk (h*g⁻¹))).val
  rw [compactOrbitHomeomorph_apply_mk,hh]
  change (compactOrbitHomeomorph ψ q
    ((compactOrbitHomeomorph ψ q).symm
      ((Homeomorph.setCongr (same_actual_orbit ψ p g))
        (compactOrbitHomeomorph ψ p (QuotientGroup.mk h))))).val = _
  rw [Homeomorph.apply_symm_apply]
  rfl

#print axioms orbit_map_continuous
#print axioms stabilizer_isClosed
#print axioms cosetOrbitEquiv_continuous
#print axioms compactOrbitHomeomorph
#print axioms compactOrbitHomeomorph_apply_mk
#print axioms compactOrbitHomeomorph_equivariant
#print axioms compact_actual_orbit
#print axioms closed_actual_orbit
#print axioms same_actual_orbit
#print axioms compactOrbitCosetChange_mk
end CannasHarness.Smooth.Ch22OrbitStabilizer
