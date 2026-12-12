import CannasHarness.Chapter30ActualVectorCompactMoserSuspension

/-! Globally exact vector moment and original-group symmetry laws
of the true cutoff suspension field, including outside its support. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {I F Z D G : Type*} [Fintype I] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  {r δ : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "L" => N×ℝ
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IP" => 𝓘(ℝ,(F×Y)×ℝ)

variable {φ : SmoothAction D G F Z}
  {σ Ω : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 2}
  {P : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 1}
  {t₀ : actualNativeVectorDomainBall (I→ℝ) r} {X : I→D}

/-- True suspended vector moment component vanishes at every
point, on and off the actual compact-support region. -/
theorem actual_native_vector_moser_suspension_zero_moment
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) (q : L) :
    (show (F×Y)×ℝ from (actualNativeVectorMoserSuspension h).atPoint q).1.2=0 := by
  let b := actualNativeVectorMoserWeight h.radius_pos q
  let U : F×Y := actualNativeSignedPencilField σ Ω P q.2 q.1
  change b • U.2=0
  by_cases hb : b=0
  · rw [hb,zero_smul]
  · have hq := actual_native_vector_moser_compact_region_inside h.radius_pos
      (actual_native_vector_moser_weight_tsupport h.radius_pos (subset_closure hb))
    have hV : U.2=0 := (h.field_horizontal q.2 (Ioo_subset_Icc_self hq.1) q.1 hq.2).1
    rw [hV,smul_zero]

/-- Exactly the single true cutoff is the artificial clock derivative. -/
theorem actual_native_vector_moser_suspension_clock_value
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) (q : L) :
    (show (F×Y)×ℝ from (actualNativeVectorMoserSuspension h).atPoint q).2=
      actualNativeVectorMoserWeight h.radius_pos q := by
  change actualNativeVectorMoserWeight h.radius_pos q*1=_
  rw [mul_one]

theorem actual_native_vector_moser_suspension_zero_level
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) (z : Z) (s : ℝ) :
    (show (F×Y)×ℝ from (actualNativeVectorMoserSuspension h).atPoint ((z,t₀),s)).1=0 := by
  change actualNativeVectorMoserWeight h.radius_pos ((z,t₀),s) •
    (show F×Y from actualNativeSignedPencilField σ Ω P s (z,t₀))=0
  rw [h.field_zero,smul_zero]

/-- The true full original equivariance of the actual cutoff
suspension, including outside support. The same cutoff is invariant
because the true lifted action fixes both vector moment and time. -/
theorem actual_native_vector_moser_suspension_equivariant
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) (g : G) (q : L) :
    let ψ := actualNativeVectorMoserSuspendedAction (I:=I) (r:=r) φ
    let V := actualNativeVectorMoserSuspension h
    (show (F×Y)×ℝ from V.atPoint (ψ.action g q))=
      (show ((F×Y)×ℝ)→L[ℝ]((F×Y)×ℝ) from mfderiv IP IP (ψ.action g) q) (V.atPoint q) := by
  let a : N→N := actualConstantClockAction φ g
  let ψ := actualNativeVectorMoserSuspendedAction (I:=I) (r:=r) φ
  let V := actualNativeVectorMoserSuspension h
  let W : F×Y := actualNativeSignedPencilField σ Ω P q.2 q.1
  let W' : F×Y := actualNativeSignedPencilField σ Ω P q.2 (a q.1)
  let B : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH a q.1
  let D : ((F×Y)×ℝ)→L[ℝ]((F×Y)×ℝ) := mfderiv IP IP (ψ.action g) q
  let b := actualNativeVectorMoserWeight h.radius_pos q
  have hbEq : actualNativeVectorMoserWeight h.radius_pos (ψ.action g q)=b := rfl
  change actualNativeVectorMoserWeight h.radius_pos (ψ.action g q) • (W',1)=D (b • (W,1))
  rw [hbEq,map_smul]
  by_cases hb : b=0
  · rw [hb,zero_smul,zero_smul]
  · have hq := actual_native_vector_moser_compact_region_inside h.radius_pos
      (actual_native_vector_moser_weight_tsupport h.radius_pos (subset_closure hb))
    have hF : W'=B W := h.field_equivariant q.2 (Ioo_subset_Icc_self hq.1) g q.1 hq.2
    have hJ : D (W,1)=(B W,1) := actual_native_vector_moser_suspended_action_jet φ g q (W,1)
    rw [hJ,hF]

#print axioms actual_native_vector_moser_suspension_zero_moment
#print axioms actual_native_vector_moser_suspension_clock_value
#print axioms actual_native_vector_moser_suspension_zero_level
#print axioms actual_native_vector_moser_suspension_equivariant
end CannasHarness.Smooth.Ch30BookCircle
