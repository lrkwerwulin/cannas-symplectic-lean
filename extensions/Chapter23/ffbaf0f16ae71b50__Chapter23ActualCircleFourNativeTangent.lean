import CannasHarness.Chapter23ActualCircleFourCoordinateReduction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Cannas §23.1, PDF149 b007. True tangent transport of the four
dimensional circle coordinate calculation. Genuine open charts are
provided as in the author's choice of adapted local coordinates. We
prove the derivative identities rather than supplying them as data. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Function Filter Set Topology Manifold
open scoped Manifold ContDiff

namespace CannasHarness.Ch23CircleFourNativeTangent
open Ch23CircleFourCoordinateReduction

abbrev NativeTwo (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 2]→L[ℝ] ℝ

abbrev ZeroLevel {M : Type} (μ : M → ℝ) := {x : M // μ x = 0}

/-- The actual scalar μ-coordinate among the author's four coordinates. -/
def momentCoord : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 1

/-- The local θ-line for the genuine orbit parametrization at the
point with coordinates z. -/
def thetaLine (z : V 4) (t : ℝ) : V 4 := z + t • axis 0

private def thetaLinear : ℝ →L[ℝ] V 4 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (axis 0)

private theorem thetaLine_hasMFDerivAt (z : V 4) :
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V 4) (thetaLine z) 0 thetaLinear := by
  have h : HasFDerivAt (fun t : ℝ ↦ z + thetaLinear t) (0 + thetaLinear) 0 :=
    (hasFDerivAt_const z (0 : ℝ)).add thetaLinear.hasFDerivAt
  have h' : HasFDerivAt (thetaLine z) thetaLinear 0 := by
    change HasFDerivAt (fun t : ℝ ↦ z + thetaLinear t) thetaLinear 0
    simpa only [zero_add] using h
  exact h'.hasMFDerivAt

variable {E L F M Q : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace Q] [ChartedSpace F Q]

local notation "IE" => 𝓘(ℝ,E)
local notation "IL" => 𝓘(ℝ,L)
local notation "IF" => 𝓘(ℝ,F)
local notation "I₄" => 𝓘(ℝ,V 4)
local notation "I₃" => 𝓘(ℝ,V 3)
local notation "I₂" => 𝓘(ℝ,V 2)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (μ : M → ℝ) [ChartedSpace L (ZeroLevel μ)]
  (π : ZeroLevel μ → Q) (p : ZeroLevel μ)

/-- The precise supplied adapted local charts. The genuine zero
level is the literal moment-fiber subtype. The projection, the
orbit parametrization, and their coordinate identities are data.
No tangent, rank, or pullback identity is included. -/
structure NativeAdaptedCircleFourAt where
  a : OpenPartialHomeomorph (V 4) M
  b : OpenPartialHomeomorph (ZeroLevel μ) (V 3)
  c : OpenPartialHomeomorph Q (V 2)
  orbit : ℝ → M
  a_smooth₁ : a.MDifferentiable I₄ IE
  b_smooth₁ : b.MDifferentiable IL I₃
  c_smooth₁ : c.MDifferentiable IF I₂
  b_mem : p ∈ b.source
  a_mem : includeZero (b p) ∈ a.source
  c_mem : π p ∈ c.source
  π_diff : MDifferentiableAt IL IF π p
  μ_diff : MDifferentiableAt IE IR μ p.val
  incl_eq : (Subtype.val : ZeroLevel μ → M) =ᶠ[𝓝 p]
    (a : V 4 → M) ∘ (includeZero : V 3 → V 4) ∘ (b : ZeroLevel μ → V 3)
  proj_eq : (c : Q → V 2) ∘ π =ᶠ[𝓝 p] (projectEta : V 3 → V 2) ∘ (b : ZeroLevel μ → V 3)
  μ_eq : μ ∘ (a : V 4 → M) =ᶠ[𝓝 (includeZero (b p))] (momentCoord : V 4 → ℝ)
  orbit_eq : orbit =ᶠ[𝓝 (0 : ℝ)] (a : V 4 → M) ∘ thetaLine (includeZero (b p))

variable (h : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ π p)

local notation "Z" => ZeroLevel μ
local notation "ι" => (Subtype.val : Z → M)
local notation "z" => includeZero (h.b p)

def ambientChartDerivative : V 4 →L[ℝ] E := mfderiv I₄ IE h.a z
def levelChartDerivative : L →L[ℝ] V 3 := mfderiv IL I₃ h.b p
def quotientChartDerivative : F →L[ℝ] V 2 := mfderiv IF I₂ h.c (π p)

/-- The actual infinitesimal orbit at time zero, not a supplied vector
declared equal to the chart θ-axis. -/
def actualOrbitVelocity : E := (mfderiv IR IE h.orbit (0 : ℝ) : ℝ →L[ℝ] E) (1 : ℝ)

def actualMomentDerivative : E →L[ℝ] ℝ := mfderiv IE IR μ p.val

local notation "A" => ambientChartDerivative μ π p h
local notation "B" => levelChartDerivative μ π p h
local notation "C" => quotientChartDerivative μ π p h
local notation "X" => actualOrbitVelocity μ π p h
local notation "Dμ" => actualMomentDerivative μ p

theorem ambientChartDerivative_bijective : Bijective A :=
  h.a_smooth₁.mfderiv_bijective h.a_mem

theorem quotientChartDerivative_bijective : Bijective C :=
  h.c_smooth₁.mfderiv_bijective h.c_mem

theorem actual_level_inclusion_tangent :
    (mfderiv IL IE ι p : L →L[ℝ] E) = (A).comp (includeZero.comp B) := by
  have hb := h.b_smooth₁.mdifferentiableAt h.b_mem
  have ha := h.a_smooth₁.mdifferentiableAt h.a_mem
  have hj : MDifferentiableAt I₃ I₄ (includeZero : V 3 → V 4) (h.b p) :=
    includeZero.mdifferentiableAt
  have hbj := hj.comp p hb
  have h₁ := mfderiv_comp p ha hbj
  rw [mfderiv_comp p hj hb,includeZero.mfderiv_eq] at h₁
  exact (h.incl_eq.mfderiv_eq (I := IL) (I' := IE)).trans h₁

theorem actual_projection_tangent :
    (C).comp (mfderiv IL IF π p : L →L[ℝ] F) = projectEta.comp B := by
  have hb := h.b_smooth₁.mdifferentiableAt h.b_mem
  have hc := h.c_smooth₁.mdifferentiableAt h.c_mem
  have hp : MDifferentiableAt I₃ I₂ (projectEta : V 3 → V 2) (h.b p) :=
    projectEta.mdifferentiableAt
  have h₁ := mfderiv_comp p hc h.π_diff
  have h₂ := mfderiv_comp p hp hb
  rw [projectEta.mfderiv_eq] at h₂
  exact h₁.symm.trans ((h.proj_eq.mfderiv_eq (I := IL) (I' := I₂)).trans h₂)

theorem actual_moment_tangent :
    (Dμ).comp A = momentCoord := by
  have ha := h.a_smooth₁.mdifferentiableAt h.a_mem
  have he : p.val = h.a z := h.incl_eq.eq_of_nhds
  have hm : MDifferentiableAt IE IR μ (h.a z) := he ▸ h.μ_diff
  have hc := mfderiv_comp z hm ha
  have hf := h.μ_eq.mfderiv_eq (I := I₄) (I' := IR)
  rw [momentCoord.mfderiv_eq] at hf
  rw [← he] at hc
  exact hc.symm.trans hf

theorem actual_theta_orbit_tangent : A (axis 0) = X := by
  have hl := thetaLine_hasMFDerivAt z
  have hz : thetaLine z 0 = z := by simp [thetaLine]
  have ha : MDifferentiableAt I₄ IE (h.a : V 4 → M) z :=
    h.a_smooth₁.mdifferentiableAt h.a_mem
  have hc := mfderiv_comp_of_eq ha hl.mdifferentiableAt hz
  rw [hl.mfderiv,hz] at hc
  have hf := (h.orbit_eq.mfderiv_eq (I := IR) (I' := IE)).trans hc
  have h' := (DFunLike.congr_fun hf (1 : ℝ)).symm
  change (A) (thetaLinear (1 : ℝ)) = X at h'
  simpa only [thetaLinear, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul] using h'

private theorem evaluate_pullback {V₁ V₂ : Type}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (w : NativeTwo V₂) (J : V₁ →L[ℝ] V₂) (u v : V₁) :
    (w.compContinuousLinearMap J) ![u,v] = w ![J u,J v] := by
  exact congrArg w (funext (by intro i; fin_cases i <;> rfl))

private theorem pullback_nondegenerate_of_bijective {V₁ V₂ : Type}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (w : NativeTwo V₂) (J : V₁ →L[ℝ] V₂) (hJ : Bijective J)
    (hw : ∀ u : V₂, (∀ v : V₂, w ![u,v] = 0) → u = 0) :
    ∀ u : V₁, (∀ v : V₁, (w.compContinuousLinearMap J) ![u,v] = 0) → u = 0 := by
  intro u hu
  apply hJ.1
  rw [map_zero]
  apply hw
  intro v
  obtain ⟨x,rfl⟩ := hJ.2 v
  exact (evaluate_pullback w J u x).symm.trans (hu x)

/-- The ambient jet in the chosen true inverse chart. -/
def actualCoordinateTensor (w : NativeTwo E) : Two 4 := w.compContinuousLinearMap A

local notation "wc" => actualCoordinateTensor μ π p h

theorem coordinate_hamilton_from_actual (w : NativeTwo E)
    (hw : ∀ v : E, w ![X,v] = (mfderiv IE IR μ p.val : E →L[ℝ] ℝ) v) :
    ∀ v : V 4, evaluate (wc w) (axis 0) v = v 1 := by
  intro v
  change (w.compContinuousLinearMap A) ![axis 0,v] = v 1
  rw [evaluate_pullback,actual_theta_orbit_tangent]
  exact (hw (A v)).trans (DFunLike.congr_fun (actual_moment_tangent μ π p h) v)

theorem coordinate_nondegenerate_from_actual (w : NativeTwo E)
    (hw : ∀ u : E, (∀ v : E, w ![u,v] = 0) → u = 0) :
    ∀ u : V 4, (∀ v : V 4, evaluate (wc w) u v = 0) → u = 0 :=
  pullback_nondegenerate_of_bijective w A (ambientChartDerivative_bijective μ π p h) hw

/-- The actual tensor at the target of the supplied quotient
projection, using its genuine tangent coordinate map. -/
def actualTransverseTangentTensor (w : NativeTwo E) : NativeTwo F :=
  (reducedAt (wc w)).compContinuousLinearMap C

local notation "η" => actualTransverseTangentTensor μ π p h

/-- The original equality through the real derivatives of inclusion
and projection at the point, not only through literal coordinate
matrices written without a chart-compatibility proof. -/
theorem actual_tangent_pullbacks_equal (w : NativeTwo E)
    (hw : ∀ v : E, w ![X,v] = (mfderiv IE IR μ p.val : E →L[ℝ] ℝ) v) :
    w.compContinuousLinearMap (mfderiv IL IE ι p : L →L[ℝ] E) =
      (η w).compContinuousLinearMap (mfderiv IL IF π p : L →L[ℝ] F) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hc := coordinate_hamilton_from_actual μ π p h w hw
  have hj := actual_level_inclusion_tangent μ π p h
  have hp := actual_projection_tangent μ π p h
  rw [hj]
  have h₁ := congrArg (fun x : Two 3 ↦ x (fun j ↦ B (v j)))
    (native_zero_level_pullback (wc w) hc)
  change w (fun j : Fin 2 ↦ A (includeZero (B (v j)))) =
    reducedAt (wc w) (fun j : Fin 2 ↦ projectEta (B (v j))) at h₁
  change w (fun j : Fin 2 ↦ A (includeZero (B (v j)))) =
    reducedAt (wc w) (fun j : Fin 2 ↦ C ((mfderiv IL IF π p : L →L[ℝ] F) (v j)))
  exact h₁.trans (congrArg (reducedAt (wc w))
    (funext fun j ↦ (DFunLike.congr_fun hp (v j)).symm))

theorem actual_transverse_tensor_nondegenerate (w : NativeTwo E)
    (hh : ∀ v : E, w ![X,v] = (mfderiv IE IR μ p.val : E →L[ℝ] ℝ) v)
    (hn : ∀ u : E, (∀ v : E, w ![u,v] = 0) → u = 0) :
    ∀ u : F, (∀ v : F, (η w) ![u,v] = 0) → u = 0 :=
  pullback_nondegenerate_of_bijective (reducedAt (wc w)) C
    (quotientChartDerivative_bijective μ π p h)
    (reducedAt_nondegenerate (wc w) (coordinate_hamilton_from_actual μ π p h w hh)
      (coordinate_nondegenerate_from_actual μ π p h w hn))

#print axioms actual_level_inclusion_tangent
#print axioms actual_projection_tangent
#print axioms actual_moment_tangent
#print axioms actual_theta_orbit_tangent
#print axioms coordinate_hamilton_from_actual
#print axioms actual_tangent_pullbacks_equal
#print axioms actual_transverse_tensor_nondegenerate

end CannasHarness.Ch23CircleFourNativeTangent

