import CannasHarness.Chapter29LiteralBookWPhysicalMovingPhaseReadout
import CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2450000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalActiveProduct
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
open CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalJointPhase
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalMovingPhaseReadout

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "T" => (K → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "Pₐ" => BookWPhysicalActiveRegion normal bound rows
local notation "Yₐ" => BookWPhysicalActiveStratum normal bound rows
local notation "Zₐ" => BookWPhysicalActiveRepresentatives normal bound rows
local notation "πₐ" => bookWPhysicalActiveProject normal bound rows
local notation "pₐ" => bookWPhysicalActiveStratumMoment normal bound rows
local notation "σ" => bookWPhysicalPositiveLevel normal bound rows
local notation "Hₐ" => bookWPhysicalRegionPhaseGroup normal rows
local notation "Tₐ" => (fun A : Set D => T ⧸ Hₐ A)
local notation "m" => (fun A : Set D => QuotientAddGroup.mk' (Hₐ A))
local notation "pθ" => bookWPhysicalMovingPhase normal bound rows

/-- A movable physical point is obtained by rotating the *same*
positive-real section at the very moment label in the input. -/
def bookWPhysicalMovingOrbit (hβ : Surjective β) (A : Set D) (q : Pₐ A) (t : T) : Yₐ hβ A :=
  ⟨res hβ t (πw (σ q.val)),by
    rw [bookWPhysicalResidual_moment,bookWPhysicalPositiveLevel_moment]
    exact q.property⟩

local notation "O" => bookWPhysicalMovingOrbit normal bound rows

theorem bookWPhysicalMovingOrbit_moment (hβ : Surjective β) (A : Set D) (q : Pₐ A) (t : T) :
    pₐ hβ A (O hβ A q t) = q := by
  apply Subtype.ext
  apply Subtype.ext
  change μ hβ (res hβ t (πw (σ q.val))) = q.val.val
  rw [bookWPhysicalResidual_moment,bookWPhysicalPositiveLevel_moment]

theorem bookWPhysicalMovingOrbit_eq_iff (hβ : Surjective β) (A : Set D) (q : Pₐ A) (t u : T) :
    O hβ A q t = O hβ A q u ↔ (m A) t = (m A) u := by
  let x := πw (σ q.val)
  have hq : μ hβ x = q.val.val := bookWPhysicalPositiveLevel_moment normal bound rows hβ q.val
  have hA := bookWPhysicalRegionPhaseGroup_eq_actual normal bound rows A (μ hβ x) (by
    rw [hq]
    exact q.property)
  have he := bookWPhysicalFibreOrbit_eq_iff normal bound rows hβ x t u
  rw [← hA] at he
  constructor
  · intro h
    have hbase := congrArg (fun y : Yₐ hβ A => y.val) h
    exact he.mp (Subtype.ext hbase)
  · intro h
    have hbase := congrArg
      (fun y : BookWPhysicalMomentFibre normal bound rows hβ (μ hβ x) => y.val) (he.mpr h)
    exact Subtype.ext hbase

/-- The entire support-region map is continuous in the real moment
parameters *and* the phase parameters. -/
theorem bookWPhysicalMovingOrbit_joint_continuous (hβ : Surjective β) (A : Set D) :
    Continuous (fun p : Pₐ A × T => O hβ A p.1 p.2) := by
  apply Continuous.subtype_mk
  have hq : Continuous (fun q : Pₐ A => πw (σ q.val)) :=
    (bookWPhysicalProject_continuous normal bound rows).comp
      ((bookWPhysicalPositiveLevel_continuous normal bound rows).comp continuous_subtype_val)
  exact (bookWPhysicalResidual_joint_continuous normal bound rows hβ).comp
    (continuous_snd.prodMk (hq.comp continuous_fst))

/-- One fixed quotient by the actual active subgroup works for the
whole constant-support region; no orbit-origin choice per label. -/
def bookWPhysicalActiveProductMap (hβ : Surjective β) (A : Set D) (p : Pₐ A × Tₐ A) :
    Yₐ hβ A :=
  (Quotient.lift (fun t => O hβ A p.1 t)
    (fun t u h => (bookWPhysicalMovingOrbit_eq_iff normal bound rows hβ A p.1 t u).mpr
      (Quotient.sound h))) p.2

local notation "G" => bookWPhysicalActiveProductMap normal bound rows

theorem bookWPhysicalActiveProductMap_apply (hβ : Surjective β) (A : Set D) (q : Pₐ A) (t : T) :
    G hβ A (q,(m A) t) = O hβ A q t := rfl

theorem bookWPhysicalActiveProductMap_moment (hβ : Surjective β) (A : Set D) (p : Pₐ A × Tₐ A) :
    pₐ hβ A (G hβ A p) = p.1 := by
  obtain ⟨q,v⟩ := p
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (Hₐ A) v
  exact bookWPhysicalMovingOrbit_moment normal bound rows hβ A q t

theorem bookWPhysicalActiveProductMap_continuous (hβ : Surjective β) (A : Set D) :
    Continuous (G hβ A) := by
  have hId : IsOpenQuotientMap (@id (Pₐ A)) := ⟨surjective_id,continuous_id,IsOpenMap.id⟩
  have hp := hId.prodMap (QuotientAddGroup.isOpenQuotientMap_mk (N := Hₐ A))
  exact hp.isQuotientMap.continuous_iff.mpr (bookWPhysicalMovingOrbit_joint_continuous normal bound rows hβ A)

theorem bookWPhysicalActiveProductMap_readout (hβ : Surjective β) (A : Set D) (w : Zₐ hβ A) :
    G hβ A (pₐ hβ A (πₐ hβ A w),(m A) (b (pθ hβ A w))) = πₐ hβ A w := by
  apply Subtype.ext
  change res hβ (b (pθ hβ A w)) (πw (σ (pₐ hβ A (πₐ hβ A w)).val)) = πw w.val
  rw [bookWPhysicalResidualRotation_project,bookWPhysicalMovingPhase_rotation]

theorem bookWPhysicalActiveProductMap_bijective (hβ : Surjective β) (A : Set D) :
    Bijective (G hβ A) := by
  constructor
  · rintro ⟨q,s⟩ ⟨q',t⟩ h
    have hq : q = q' := (bookWPhysicalActiveProductMap_moment normal bound rows hβ A (q,s)).symm.trans
      ((congrArg (pₐ hβ A) h).trans (bookWPhysicalActiveProductMap_moment normal bound rows hβ A (q',t)))
    subst q'
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (Hₐ A) s
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (Hₐ A) t
    exact congrArg (fun t => (q,t)) ((bookWPhysicalMovingOrbit_eq_iff normal bound rows hβ A q a c).mp h)
  · intro y
    obtain ⟨w,rfl⟩ := (bookWPhysicalActiveProject_isOpenQuotientMap normal bound rows hβ A).surjective y
    exact ⟨_,bookWPhysicalActiveProductMap_readout normal bound rows hβ A w⟩

def bookWPhysicalActiveProductEquiv (hβ : Surjective β) (A : Set D) :
    (Pₐ A × Tₐ A) ≃ Yₐ hβ A :=
  Equiv.ofBijective (G hβ A) (bookWPhysicalActiveProductMap_bijective normal bound rows hβ A)

local notation "e" => bookWPhysicalActiveProductEquiv normal bound rows

theorem bookWPhysicalActiveProductEquiv_inverse_project (hβ : Surjective β) (A : Set D)
    (w : Zₐ hβ A) :
    (e hβ A).symm (πₐ hβ A w) = (pₐ hβ A (πₐ hβ A w),(m A) (b (pθ hβ A w))) := by
  apply (e hβ A).injective
  rw [(e hβ A).apply_symm_apply]
  exact (bookWPhysicalActiveProductMap_readout normal bound rows hβ A w).symm

theorem bookWPhysicalActiveProductEquiv_inverse_continuous (hβ : Surjective β) (A : Set D) :
    Continuous (e hβ A).symm := by
  apply (bookWPhysicalActiveProject_isOpenQuotientMap normal bound rows hβ A).isQuotientMap.continuous_iff.mpr
  have he : ((e hβ A).symm : Yₐ hβ A → Pₐ A × Tₐ A) ∘ πₐ hβ A =
      fun w => (pₐ hβ A (πₐ hβ A w),(m A) (b (pθ hβ A w))) :=
    funext (bookWPhysicalActiveProductEquiv_inverse_project normal bound rows hβ A)
  rw [he]
  have hμ := (bookWPhysicalActiveStratumMoment_continuous normal bound rows hβ A).comp
    (bookWPhysicalActiveProject_isOpenQuotientMap normal bound rows hβ A).continuous
  have hθ := (QuotientAddGroup.isOpenQuotientMap_mk (N := Hₐ A)).continuous.comp
    ((bookWPhysicalPhaseNormal_continuous normal rows).comp
      (bookWPhysicalMovingPhase_continuous normal bound rows hβ A))
  exact hμ.prodMk hθ

/-- One actual product across a whole varying physical support
stratum, with its inherited topology and the literal normal phases. -/
def bookWPhysicalActiveProductHomeo (hβ : Surjective β) (A : Set D) :
    (Pₐ A × Tₐ A) ≃ₜ Yₐ hβ A where
  toEquiv := e hβ A
  continuous_toFun := bookWPhysicalActiveProductMap_continuous normal bound rows hβ A
  continuous_invFun := bookWPhysicalActiveProductEquiv_inverse_continuous normal bound rows hβ A

local notation "Φ" => bookWPhysicalActiveProductHomeo normal bound rows

theorem bookWPhysicalActiveProductHomeo_moment (hβ : Surjective β) (A : Set D) (p : Pₐ A × Tₐ A) :
    pₐ hβ A (Φ hβ A p) = p.1 :=
  bookWPhysicalActiveProductMap_moment normal bound rows hβ A p

theorem bookWPhysicalActiveProductHomeo_apply (hβ : Surjective β) (A : Set D) (q : Pₐ A) (t : T) :
    (Φ hβ A (q,(m A) t)).val = res hβ t (πw (σ q.val)) := rfl

theorem bookWPhysicalActiveProductHomeo_inverse_project (hβ : Surjective β) (A : Set D)
    (w : Zₐ hβ A) :
    (Φ hβ A).symm (πₐ hβ A w) = (pₐ hβ A (πₐ hβ A w),(m A) (b (pθ hβ A w))) :=
  bookWPhysicalActiveProductEquiv_inverse_project normal bound rows hβ A w

#print axioms bookWPhysicalMovingOrbit_moment
#print axioms bookWPhysicalMovingOrbit_eq_iff
#print axioms bookWPhysicalMovingOrbit_joint_continuous
#print axioms bookWPhysicalActiveProductMap_apply
#print axioms bookWPhysicalActiveProductMap_moment
#print axioms bookWPhysicalActiveProductMap_continuous
#print axioms bookWPhysicalActiveProductMap_readout
#print axioms bookWPhysicalActiveProductMap_bijective
#print axioms bookWPhysicalActiveProductEquiv_inverse_project
#print axioms bookWPhysicalActiveProductEquiv_inverse_continuous
#print axioms bookWPhysicalActiveProductHomeo_moment
#print axioms bookWPhysicalActiveProductHomeo_apply
#print axioms bookWPhysicalActiveProductHomeo_inverse_project
end CannasHarness.Chapter29LiteralBookWPhysicalActiveProduct
