import CannasHarness.Chapter28StockConnectedStabilizerExponential
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology LinearMap Module
namespace CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28StockConnectedStabilizerExponential
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {I J : Type}

/-- The literal cone in the fixed ambient covector coordinates. Signs
are those of the book's outward normals. -/
def actualMarkedMomentCone (u : I→V) : Set (V→L[ℝ]ℝ) :=
  {ξ | ∀ i, ξ (u i)≤0}

theorem actualMarkedMomentCone_smul_mem_iff (u : I→V) (ξ : V→L[ℝ]ℝ) (a : ℝ) (ha : 0<a) :
    a • ξ ∈ actualMarkedMomentCone u ↔ ξ∈actualMarkedMomentCone u := by
  change (∀i,(a • ξ) (u i)≤0) ↔ ∀i,ξ (u i)≤0
  simp only [_root_.smul_apply,smul_eq_mul]
  constructor
  · intro h i
    by_contra! hn
    exact (not_lt_of_ge (h i)) (mul_pos ha hn)
  · intro h i
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (h i)

/-- Equality of honest cone germs already implies equality of the
whole cones, by rescaling each actual covector into the common ball. -/
theorem actualMarkedMomentCone_eq_of_germ (u : I→V) (v : J→V)
    (h : (fun ξ => ξ∈actualMarkedMomentCone u) =ᶠ[𝓝 0] (fun ξ => ξ∈actualMarkedMomentCone v)) :
    actualMarkedMomentCone u=actualMarkedMomentCone v := by
  have hev : {ξ : V→L[ℝ]ℝ |
    (ξ∈actualMarkedMomentCone u)=(ξ∈actualMarkedMomentCone v)}∈𝓝 0 := h
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hev
  ext ξ
  let a := ε/(‖ξ‖+1)
  have hp : 0<‖ξ‖+1 := by positivity
  have ha : 0<a := div_pos he hp
  have hSmall : ‖a • ξ‖<ε := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    change (ε/(‖ξ‖+1))*‖ξ‖<ε
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hp).mpr (by linarith only [show ε*0<ε*1 by simpa using he])
  have hmem : a • ξ∈Metric.ball (0:V→L[ℝ]ℝ) ε := by
    simpa only [Metric.mem_ball,dist_zero_right] using hSmall
  have hh : (a • ξ∈actualMarkedMomentCone u)=(a • ξ∈actualMarkedMomentCone v) := hb hmem
  exact (actualMarkedMomentCone_smul_mem_iff u ξ a ha).symm.trans
    ((Iff.of_eq hh).trans (actualMarkedMomentCone_smul_mem_iff v ξ a ha))

/-- The actual lineality subspace, C intersect (−C), is precisely the
annihilator of the span of the original normal directions. -/
theorem actualMarkedMomentCone_lineality (u : I→V) (ξ : V→L[ℝ]ℝ) :
    (ξ∈actualMarkedMomentCone u ∧ -ξ∈actualMarkedMomentCone u) ↔
    ξ.toLinearMap∈(Submodule.span ℝ (range u)).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨h0,h1⟩
    have hz : ∀i, ξ (u i)=0 := by
      intro i
      have hneg : -ξ (u i)≤0 := h1 i
      exact le_antisymm (h0 i) (neg_nonpos.mp hneg)
    have hk : Submodule.span ℝ (range u)≤LinearMap.ker ξ.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact LinearMap.mem_ker.mpr (hz i))
    exact fun w hw=> LinearMap.mem_ker.mp (hk hw)
  · intro h
    have hz (i:I) : ξ (u i)=0 := h (u i) (Submodule.subset_span ⟨i,rfl⟩)
    exact ⟨fun i => le_of_eq (hz i),fun i => by
      change -ξ (u i)≤0
      rw [hz i,neg_zero]⟩

theorem actualMarkedMomentCone_eq_implies_same_normal_span [FiniteDimensional ℝ V]
    (u : I→V) (v : J→V) (h : actualMarkedMomentCone u=actualMarkedMomentCone v) :
    Submodule.span ℝ (range u)=Submodule.span ℝ (range v) := by
  apply Subspace.dualAnnihilator_inj.mp
  ext φ
  let ξ := LinearMap.toContinuousLinearMap φ
  change ξ.toLinearMap∈(Submodule.span ℝ (range u)).dualAnnihilator ↔
    ξ.toLinearMap∈(Submodule.span ℝ (range v)).dualAnnihilator
  rw [←actualMarkedMomentCone_lineality,←actualMarkedMomentCone_lineality,h]

variable {n : ℕ}

/-- Marked uniqueness bridge: two ORIGINAL closed connected subgroups
with genuine local normal-cone descriptions for the SAME local moment
germ must be equal as subgroups of the identical ambient torus. The
positive-coordinate arrays do not need to be already identified. -/
theorem actualMarkedMomentGerm_determines_connected_stabilizer
    (H H' : Subgroup (Fin n→Circle))
    (hH : IsClosed (H : Set (Fin n→Circle))) (hH' : IsClosed (H' : Set (Fin n→Circle)))
    (hc : IsConnected (H : Set (Fin n→Circle))) (hc' : IsConnected (H' : Set (Fin n→Circle)))
    (u : I→Fin n→ℝ) (v : J→Fin n→ℝ)
    (hu : Submodule.span ℝ (range u)=fullRealLineSpace (actualTorusClosedLift H))
    (hv : Submodule.span ℝ (range v)=fullRealLineSpace (actualTorusClosedLift H'))
    (P : Set ((Fin n→ℝ)→L[ℝ]ℝ)) (q : (Fin n→ℝ)→L[ℝ]ℝ)
    {U U' : Set ((Fin n→ℝ)→L[ℝ]ℝ)} (hU : U∈𝓝 0) (hU' : U'∈𝓝 0)
    (hP : ∀ ξ∈U,q+ξ∈P ↔ ξ∈actualMarkedMomentCone u)
    (hP' : ∀ ξ∈U',q+ξ∈P ↔ ξ∈actualMarkedMomentCone v) : H=H' := by
  have hG : (fun ξ => ξ∈actualMarkedMomentCone u) =ᶠ[𝓝 0] (fun ξ => ξ∈actualMarkedMomentCone v) := by
    filter_upwards [hU,hU'] with ξ hξ hξ'
    exact propext ((hP ξ hξ).symm.trans (hP' ξ hξ'))
  have hC := actualMarkedMomentCone_eq_of_germ u v hG
  have hN := actualMarkedMomentCone_eq_implies_same_normal_span u v hC
  rw [hu,hv] at hN
  rw [stockConnectedStabilizer_eq_line_exponential H hH hc,
    stockConnectedStabilizer_eq_line_exponential H' hH' hc']
  apply SetLike.coe_injective
  change actualTorusPeriodization '' (fullRealLineSpace (actualTorusClosedLift H) : Set (Fin n→ℝ)) =
    actualTorusPeriodization '' (fullRealLineSpace (actualTorusClosedLift H') : Set (Fin n→ℝ))
  rw [hN]
end CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
