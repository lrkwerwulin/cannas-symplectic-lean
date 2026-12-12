import CannasHarness.Chapter30ActualVectorCouplingEquivariance
import CannasHarness.Chapter30ActualNativeRelativePrimitiveCovariance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Native flattened radial homotopy in the genuine vector moment
ball. Only the auxiliary homotopy time is flattened, not the moment
itself; every endpoint and level-direction derivative is actual. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℝ}
local notation "A" => actualNativeVectorDomainBall Y r
local notation "IY" => 𝓘(ℝ,Y)

def actualNativeVectorRadialTime (x : A) (s : ℝ) : A :=
  ⟨Real.smoothTransition s • (x:Y),by
    change dist (Real.smoothTransition s • (x:Y)) 0<r
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg s)]
    have hx : ‖(x:Y)‖<r := by simpa only [dist_zero_right] using (show dist (x:Y) 0<r from x.2)
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)).trans_lt hx⟩

theorem actual_native_vector_radial_time_slice_smooth (s : ℝ) :
    ContMDiff IY IY ∞ (fun x : A => actualNativeVectorRadialTime x s) := by
  let Q : A→A := fun x => actualNativeVectorRadialTime x s
  have hM : ContMDiff IY IY ∞ (fun x : Y => Real.smoothTransition s • x) :=
    (contDiff_const.smul contDiff_id).contMDiff
  have h : ContMDiff IY IY ∞ ((Subtype.val : A→Y) ∘ Q) := hM.comp contMDiff_subtype_val
  exact (ContMDiff.subtypeVal_comp_iff A Q).mp h

variable {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "N" => Z×A
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IZ" => ModelWithCorners.prod IF IY
local notation "IP" => ModelWithCorners.prod IH IR

def actualNativeFlatVectorRadial (q : N×ℝ) : N := (q.1.1,actualNativeVectorRadialTime q.1.2 q.2)

theorem actual_native_flat_vector_radial_smooth :
    ContMDiff IP IH ∞ (actualNativeFlatVectorRadial : N×ℝ→N) := by
  let h : N×ℝ→A := fun q => actualNativeVectorRadialTime q.1.2 q.2
  have hx : ContMDiff IP IY ∞ (fun q : N×ℝ => (q.1.2:Y)) := by
    have h₀ : ContMDiff IH IY ∞ (fun p : N => (p.2:Y)) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_subtype_val.comp contMDiff_snd
    exact h₀.comp contMDiff_fst
  have hs : ContMDiff IP IR ∞ (fun q : N×ℝ => Real.smoothTransition q.2) :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd
  have hM : ContMDiff (ModelWithCorners.prod IR IY) IY ∞ (fun q : ℝ×Y => q.1 • q.2) := by
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact (contDiff_fst.smul contDiff_snd).contMDiff
  have hh : ContMDiff IP IY ∞ h :=
    (ContMDiff.subtypeVal_comp_iff A h).mp (hM.comp (hs.prodMk hx))
  have hz : ContMDiff IP IF ∞ (fun q : N×ℝ => q.1.1) := by
    have h₀ : ContMDiff IH IF ∞ (Prod.fst : N→Z) := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
    exact h₀.comp contMDiff_fst
  have hC : ContMDiff IP IZ ∞ (actualNativeFlatVectorRadial : N×ℝ→N) := hz.prodMk hh
  have hEq : IH=IZ := modelWithCornersSelf_prod
  exact hEq.symm ▸ hC

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z] in
theorem actual_native_flat_vector_radial_at_one (p : N) :
    actualNativeFlatVectorRadial (p,1)=p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change Real.smoothTransition 1 • (p.2:Y)=(p.2:Y)
  rw [Real.smoothTransition.one,one_smul]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z] in
theorem actual_native_flat_vector_radial_at_zero (t₀ : A) (h0 : (t₀:Y)=0) (p : N) :
    actualNativeFlatVectorRadial (p,0)=(p.1,t₀) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change Real.smoothTransition 0 • (p.2:Y)=(t₀:Y)
  rw [Real.smoothTransition.zero,zero_smul,h0]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z] in
theorem actual_native_flat_vector_radial_fixes_zero (t₀ : A) (h0 : (t₀:Y)=0) (z : Z) (s : ℝ) :
    actualNativeFlatVectorRadial ((z,t₀),s)=(z,t₀) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change Real.smoothTransition s • (t₀:Y)=(t₀:Y)
  rw [h0,smul_zero]

/-- The genuine derivative of the auxiliary radial homotopy fixes
every original level direction with zero moment/time components. -/
theorem actual_native_flat_vector_radial_level_jet (p : N) (s : ℝ) (u : F) :
    let T : ((F×Y)×ℝ)→L[ℝ](F×Y) := mfderiv IP IH actualNativeFlatVectorRadial (p,s)
    T ((u,0),0)=(u,0) := by
  let H : N×ℝ→N := actualNativeFlatVectorRadial
  let q : A→A := fun x => actualNativeVectorRadialTime x s
  let B : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH (fun x : N => H (x,s)) p
  let T : ((F×Y)×ℝ)→L[ℝ](F×Y) := mfderiv IP IH H (p,s)
  have hB : B=T.comp (ContinuousLinearMap.inl ℝ (F×Y) ℝ) :=
    actual_native_global_homotopy_slice_derivative H actual_native_flat_vector_radial_smooth p s
  let D : Y→L[ℝ]Y := mfderiv IY IY q p.2
  have hD : B=(ContinuousLinearMap.id ℝ F).prodMap D := by
    change (show (F×Y)→L[ℝ](F×Y) from mfderiv IH IH (Prod.map (id : Z→Z) q) p)=_
    rw [modelWithCornersSelf_prod,mfderiv_prodMap (mdifferentiableAt_id (I:=IF))
      ((actual_native_vector_radial_time_slice_smooth s).mdifferentiableAt (by simp)),mfderiv_id]
    rfl
  have h : T ((u,0),0)=B (u,0) := (congrArg (fun L : (F×Y)→L[ℝ](F×Y) => L (u,0)) hB).symm
  change T ((u,0),0)=(u,0)
  rw [h,hD]
  exact Prod.ext rfl (map_zero D)

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

theorem actual_native_flat_vector_radial_commutes_clock_action
    (φ : SmoothAction D G F Z) (g : G) (p : N) (s : ℝ) :
    actualNativeFlatVectorRadial (actualConstantClockAction φ g p,s)=
      actualConstantClockAction φ g (actualNativeFlatVectorRadial (p,s)) := rfl

#print axioms actual_native_vector_radial_time_slice_smooth
#print axioms actual_native_flat_vector_radial_smooth
#print axioms actual_native_flat_vector_radial_at_one
#print axioms actual_native_flat_vector_radial_at_zero
#print axioms actual_native_flat_vector_radial_fixes_zero
#print axioms actual_native_flat_vector_radial_level_jet
#print axioms actual_native_flat_vector_radial_commutes_clock_action
end CannasHarness.Smooth.Ch30BookCircle
