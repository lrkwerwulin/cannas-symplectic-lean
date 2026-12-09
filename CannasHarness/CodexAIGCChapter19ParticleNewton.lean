import CannasHarness.CodexAIGCVariation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Newton equation for the finite particle configuration
Cannas da Silva §19.2, physical PDF 122:b003. This does not assert
action minimization or derive the equations from the action. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Variation

abbrev ParticlePosition := EuclideanSpace ℝ (Fin 3)

/-- Inclusion of a displacement of just one particle into configuration space. -/
def particleDisplacement {n : ℕ} (i : Fin n) (v : ParticlePosition) :
    Configuration n := Function.update 0 i v

/-- Variation of the potential with respect to only the position of particle `i`. -/
def particlePotentialSlice {n : ℕ} (V : Configuration n → ℝ)
    (q : Configuration n) (i : Fin n) : ParticlePosition → ℝ :=
  fun x ↦ V (q + particleDisplacement i (x - q i))

/-- The printed Newton equation for each of the particles: use the
Euclidean inner product to read the acceleration as a covector. -/
def NewtonParticleEquation {n : ℕ} (masses : Fin n → ℝ) (V : Configuration n → ℝ)
    (q : ℝ → Configuration n) (t : ℝ) : Prop :=
  ∀ (i : Fin n) (v : ParticlePosition),
    innerSL ℝ (masses i • deriv (deriv (fun s ↦ q s i)) t) v =
      -fderiv ℝ (particlePotentialSlice V (q t) i) (q t i) v

/-- Chain rule: the one-particle partial differential is the full
potential differential applied to a displacement supported at that particle. -/
theorem particlePotentialSlice_fderiv_apply {n : ℕ} (V : Configuration n → ℝ)
    (q : Configuration n) (i : Fin n) (hV : DifferentiableAt ℝ V q)
    (v : ParticlePosition) :
    fderiv ℝ (particlePotentialSlice V q i) (q i) v =
      fderiv ℝ V q (particleDisplacement i v) := by
  classical
  let L : ParticlePosition →L[ℝ] Configuration n :=
    ContinuousLinearMap.pi (fun j ↦
      if j = i then ContinuousLinearMap.id ℝ ParticlePosition else 0)
  have hL (w : ParticlePosition) : L w = particleDisplacement i w := by
    funext j
    by_cases h : j = i
    · subst j
      simp [L, particleDisplacement]
    · simp [L, particleDisplacement, h]
  have hA : HasFDerivAt (fun x : ParticlePosition ↦ q + L (x - q i)) L (q i) :=
    ((L.hasFDerivAt.comp (q i) ((hasFDerivAt_id (q i)).sub_const (q i))).const_add q)
  have hbase : q + L (q i - q i) = q := by simp
  have hV' : HasFDerivAt V (fderiv ℝ V q) (q + L (q i - q i)) := by
    rw [hbase]
    exact hV.hasFDerivAt
  have hc := hV'.comp (q i) hA
  have hf : (V ∘ fun x : ParticlePosition ↦ q + L (x - q i)) =
      particlePotentialSlice V q i := by funext x; simp [particlePotentialSlice, hL]
  rw [hf] at hc
  rw [hc.fderiv]
  simp [hL]

/-- Equivalent Newton system using the full configuration differential
instead of partial derivatives with respect to the individual particles. -/
theorem newtonParticleEquation_iff_fullDifferential {n : ℕ} (masses : Fin n → ℝ)
    (V : Configuration n → ℝ) (q : ℝ → Configuration n) (t : ℝ)
    (hV : DifferentiableAt ℝ V (q t)) :
    NewtonParticleEquation masses V q t ↔
      ∀ (i : Fin n) (v : ParticlePosition),
        innerSL ℝ (masses i • deriv (deriv (fun s ↦ q s i)) t) v =
          -fderiv ℝ V (q t) (particleDisplacement i v) := by
  unfold NewtonParticleEquation
  simp only [particlePotentialSlice_fderiv_apply V (q t) _ hV]

#print axioms newtonParticleEquation_iff_fullDifferential
#print axioms particleDisplacement
#print axioms particlePotentialSlice
#print axioms NewtonParticleEquation
#print axioms particlePotentialSlice_fderiv_apply
end CannasHarness.Variation
