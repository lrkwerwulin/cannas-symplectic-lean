import CannasHarness.Chapter28ActualBalancedKernelRange
import CannasHarness.Chapter28NativeBasicTwoTensors

/-! Exact radical of the constructed source coupling, obtained from
actual native mixed slots and the derived balanced H-curve directions.
The old quotient transport and downstairs model are NOT assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCouplingRadical
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualBalancedKernelTangent
open CannasHarness.Chapter28ActualClosedCouplingHorizontal
open CannasHarness.Chapter28ActualCouplingParameterSlots
open CannasHarness.Chapter28ActualBalancedKernelRange
open CannasHarness.Chapter28NativeBasicTwoTensors

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p) (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
  (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local instance (priority := 100) productCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local notation "Omega" => actualProductCouplingTwoForm W F (omega p)
include ha homega in
/-- At EVERY actual product source point, the radical is EXACTLY
the injective range of actual balanced full-H curve tangents.
The kernel equality is derived, not a hypothesis or quotient premise. -/
theorem actualProductCouplingTwoForm_radical
    (hn : ((omega p).restrict W).Nondegenerate) (z : G×Fiber) (u : X) :
    (∀ v : X, Omega z ![u,v] = 0) ↔
      ∃ b : K, u = actualBalancedKernelTangent F W hW b z := by
  constructor
  · intro hu
    have hK : nativeLeftCoframe (D := D) z.1 u.1 ∈ K := by
      apply (nativeKernelAnnihilator_separates (ψ := ψ) (p := p) _).mp
      intro ell
      exact (actualProductCouplingTwoForm_covector F W hW (omega p) ha z u ell).symm.trans (hu _)
    let b : K := ⟨-nativeLeftCoframe (D := D) z.1 u.1,(K).neg_mem hK⟩
    let vb : X := actualBalancedKernelTangent F W hW b z
    have hFirst : vb.1 = u.1 := by
      have hT := congrArg (fun L : D →L[ℝ] D ↦ L u.1) (nativeLeftTangent_coframe (D := D) z.1)
      change nativeLeftTangent (D := D) z.1 (nativeLeftCoframe (D := D) z.1 u.1) = u.1 at hT
      change -nativeLeftTangent (D := D) z.1 (-nativeLeftCoframe (D := D) z.1 u.1) = u.1
      simpa only [map_neg,neg_neg] using hT
    let r : X := u-vb
    have hrG : r.1 = 0 := sub_eq_zero.mpr hFirst.symm
    have hr : ∀ v : X, Omega z ![r,v] = 0 := by
      intro v
      have h := tensorTwo_sub_first (Omega z) u vb v
      have hV : Omega z ![vb,v] = 0 :=
        actualProductCouplingTwoForm_vertical F W hW omega ha homega b z v
      have h0 : Omega z ![u,v] - Omega z ![vb,v] = 0 :=
        (congrArg₂ (fun a c : ℝ ↦ a-c) (hu v) hV).trans (sub_self 0)
      exact h.trans h0
    have hrPure : r = (0,r.2) := Prod.ext hrG rfl
    have hrW : r.2.2 = 0 := by
      apply hn.1
      intro w
      have h := hr (0,(0,w))
      rw [hrPure,actualProductCouplingTwoForm_parameters F W hW (omega p) ha] at h
      exact h
    have hrActual : r = (0,(r.2.1,0)) := Prod.ext hrG (Prod.ext rfl hrW)
    have hrEll : r.2.1 = 0 := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro d
      let v : X := (nativeLeftTangent (D := D) z.1 d,0)
      have h := actualProductCouplingTwoForm_covector F W hW (omega p) ha z v r.2.1
      have ht := congrArg (fun L : D →L[ℝ] D ↦ L d) (nativeLeftCoframe_tangent (D := D) z.1)
      change nativeLeftCoframe (D := D) z.1 (nativeLeftTangent (D := D) z.1 d) = d at ht
      change Omega z ![v,(0,(r.2.1,0))] = r.2.1.val
        (nativeLeftCoframe (D := D) z.1 (nativeLeftTangent (D := D) z.1 d)) at h
      rw [← hrActual,ht] at h
      have hs := tensorTwo_skew (Omega z) v r
      have h0 : Omega z ![v,r] = 0 :=
        hs.trans ((congrArg Neg.neg (hr v)).trans (neg_zero))
      change r.2.1.val d = 0
      exact h.symm.trans h0
    have hr0 : r = 0 := Prod.ext hrG (Prod.ext hrEll hrW)
    exact ⟨b,sub_eq_zero.mp hr0⟩
  · rintro ⟨b,rfl⟩ v
    exact actualProductCouplingTwoForm_vertical F W hW omega ha homega b z v

include ha homega in
/-- Same exact radical stated as membership of a CONSTRUCTED native
continuous-linear range, not a supplied vertical distribution. -/
theorem actualProductCouplingTwoForm_radical_range
    (hn : ((omega p).restrict W).Nondegenerate) (z : G×Fiber) (u : X) :
    (∀ v : X, Omega z ![u,v] = 0) ↔
      u ∈ (actualBalancedKernelLinear F W hW z).range := by
  rw [actualProductCouplingTwoForm_radical F W hW omega ha homega hn z u]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,hb.symm⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,hb.symm⟩

end CannasHarness.Chapter28ActualCouplingRadical
