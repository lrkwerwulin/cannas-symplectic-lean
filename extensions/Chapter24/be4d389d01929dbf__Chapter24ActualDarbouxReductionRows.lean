import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Cannas §24.2, the actual finite adapted Darboux coordinate equations
on ξₙ=c: restrict the real Hamiltonian, project its genuinely Hamiltonian
tangent, and keep the signs of the two discarded rows.
No global fiber constancy, original trajectory integration, or reconstruction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
open scoped BigOperators

namespace CannasHarness.Chapter24ActualDarbouxReductionRows
abbrev N (n : ℕ) := Fin n → ℝ
abbrev Reduced (n : ℕ) := N n × N n
abbrev Full (n : ℕ) := (N n × ℝ) × (N n × ℝ)

variable {n : ℕ}

def retained (z : Full n) : Reduced n := (z.1.1,z.2.1)

def fixedSlice (a c : ℝ) (r : Reduced n) : Full n :=
  ((r.1,a),(r.2,c))

def retainedL : Full n →L[ℝ] Reduced n :=
  ((ContinuousLinearMap.fst ℝ (N n) ℝ).comp
      (ContinuousLinearMap.fst ℝ (N n × ℝ) (N n × ℝ))).prod
    ((ContinuousLinearMap.fst ℝ (N n) ℝ).comp
      (ContinuousLinearMap.snd ℝ (N n × ℝ) (N n × ℝ)))

def fixedSliceL : Reduced n →L[ℝ] Full n :=
  ((ContinuousLinearMap.fst ℝ (N n) (N n)).prod (0 : Reduced n →L[ℝ] ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (N n) (N n)).prod (0 : Reduced n →L[ℝ] ℝ))

def lastPosition : Full n := ((0,1),(0,0))
def lastMomentum : Full n := ((0,0),(0,1))

/-- The actual signed canonical form on the original retained coordinates. -/
def reducedDarboux (u v : Reduced n) : ℝ :=
  ∑ i, (u.1 i * v.2 i - v.1 i * u.2 i)

/-- The printed Darboux signs, in original position-then-momentum order,
with the one last position/momentum pair split off. -/
def fullDarboux (u v : Full n) : ℝ :=
  reducedDarboux (retained u) (retained v) + u.1.2*v.2.2 - v.1.2*u.2.2

/-- The frozen last-coordinate restriction of the original Hamiltonian. -/
def restrictedHamiltonian (H : Full n → ℝ) (a c : ℝ) : Reduced n → ℝ :=
  H ∘ fixedSlice a c

theorem fixedSlice_hasFDerivAt (a c : ℝ) (r : Reduced n) :
    HasFDerivAt (fixedSlice a c) (fixedSliceL : Reduced n →L[ℝ] Full n) r := by
  have h : fixedSlice a c =
      fun z : Reduced n => fixedSliceL z + (((0 : N n),a),((0 : N n),c)) := by
    funext z
    simp [fixedSlice,fixedSliceL]
  rw [h]
  exact (fixedSliceL : Reduced n →L[ℝ] Full n).hasFDerivAt.add_const _

theorem restrictedHamiltonian_hasFDerivAt (H : Full n → ℝ)
    (a c : ℝ) (r : Reduced n) (L : Full n →L[ℝ] ℝ)
    (hH : HasFDerivAt H L (fixedSlice a c r)) :
    HasFDerivAt (restrictedHamiltonian H a c) (L.comp fixedSliceL) r :=
  hH.comp r (fixedSlice_hasFDerivAt a c r)

/-- The actual reduced tangent equation, with the sign fixed by i_X Ω=dH,
computed from the original full equation on genuine extended test tangents. -/
theorem actual_reducedDarboux_tangent (H : Full n → ℝ)
    (a c : ℝ) (r : Reduced n) (L : Full n →L[ℝ] ℝ) (X : Full n)
    (hH : HasFDerivAt H L (fixedSlice a c r))
    (hX : ∀ v, fullDarboux X v = L v) (v : Reduced n) :
    reducedDarboux (retained X) v = fderiv ℝ (restrictedHamiltonian H a c) r v := by
  calc
    _ = fullDarboux X (fixedSliceL v) := by
      simp [fullDarboux,fixedSliceL,retained]
    _ = L (fixedSliceL v) := hX _
    _ = _ := by
      rw [(restrictedHamiltonian_hasFDerivAt H a c r L hH).fderiv]
      rfl

/-- The last two rows, retaining the original scalar pairing signs. -/
theorem actual_last_Darboux_tangent_rows (L : Full n →L[ℝ] ℝ) (X : Full n)
    (hX : ∀ v, fullDarboux X v = L v) :
    X.1.2 = L (lastMomentum : Full n) ∧ X.2.2 = -L (lastPosition : Full n) := by
  have hp := hX (lastMomentum : Full n)
  have hq := hX (lastPosition : Full n)
  have hp' : X.1.2 = L (lastMomentum : Full n) := by
    simpa [fullDarboux,retained,reducedDarboux,lastMomentum] using hp
  have hq' : -X.2.2 = L (lastPosition : Full n) := by
    simpa [fullDarboux,retained,reducedDarboux,lastPosition] using hq
  exact ⟨hp',by linarith only [hq']⟩

/-- Pointwise cyclic condition, named exactly as the discarded position
derivative. It implies the literal fixed-momentum velocity is zero. -/
theorem actual_cyclic_last_momentum_zero (L : Full n →L[ℝ] ℝ) (X : Full n)
    (hX : ∀ v, fullDarboux X v = L v)
    (hcyc : L (lastPosition : Full n) = 0) : X.2.2 = 0 := by
  rw [(actual_last_Darboux_tangent_rows L X hX).2,hcyc,neg_zero]

/-- Actual time derivative of the projected curve at the original point.
This is a tangent/pointwise statement, not trajectory reconstruction. -/
theorem actual_Darboux_projected_curve_jet (γ : ℝ → Full n) (t : ℝ)
    (X : Full n) (hγ : HasDerivAt γ X t) :
    HasDerivAt (retained ∘ γ) (retained X) t :=
  (retainedL : Full n →L[ℝ] Reduced n).hasFDerivAt.comp_hasDerivAt t hγ


/-- Literal retained coordinate rows, by testing against the actual
position and momentum basis vectors of the reduced Darboux slice. -/
theorem actual_reducedDarboux_component_rows (H : Full n → ℝ)
    (a c : ℝ) (r : Reduced n) (L : Full n →L[ℝ] ℝ) (X : Full n)
    (hH : HasFDerivAt H L (fixedSlice a c r))
    (hX : ∀ v, fullDarboux X v = L v) (i : Fin n) :
    X.1.1 i = fderiv ℝ (restrictedHamiltonian H a c) r (0,Pi.single i 1) ∧
      X.2.1 i = -fderiv ℝ (restrictedHamiltonian H a c) r (Pi.single i 1,0) := by
  have hp := actual_reducedDarboux_tangent H a c r L X hH hX (0,Pi.single i 1)
  have hq := actual_reducedDarboux_tangent H a c r L X hH hX (Pi.single i 1,0)
  have hp' : X.1.1 i = fderiv ℝ (restrictedHamiltonian H a c) r (0,Pi.single i 1) := by
    simpa [reducedDarboux,retained,Pi.single_apply,mul_ite] using hp
  have hq' : -X.2.1 i = fderiv ℝ (restrictedHamiltonian H a c) r (Pi.single i 1,0) := by
    simpa [reducedDarboux,retained,Pi.single_apply,ite_mul] using hq
  exact ⟨hp',by linarith only [hq']⟩

#print axioms actual_reducedDarboux_component_rows

#print axioms restrictedHamiltonian_hasFDerivAt
#print axioms actual_reducedDarboux_tangent
#print axioms actual_last_Darboux_tangent_rows
#print axioms actual_cyclic_last_momentum_zero
#print axioms actual_Darboux_projected_curve_jet
end CannasHarness.Chapter24ActualDarbouxReductionRows
