import CannasHarness.Chapter30ActualVectorBandMixedForm

/-! The mixed block of the actual pulled symplectic form gives a
genuine smooth invariant normalized connection family on the actual
regular level, without an orbit quotient or a freeness assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

section Invariance
variable {D G F Y Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace Z] [ChartedSpace F Z] {A : Opens Y}
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IZ" => ModelWithCorners.prod IF IY
local notation "N" => Z×A

/-- The original action on the first factor has its true native
block derivative, including identity normal component. -/
theorem actual_constant_clock_action_mfderiv
    (φ : SmoothAction D G F Z) (g : G) (p : N) :
    (show (F×Y)→L[ℝ](F×Y) from mfderiv IZ IH (actualConstantClockAction (A:=A) φ g) p)=
      (show F→L[ℝ]F from mfderiv IF IF (φ.action g) p.1).prodMap (ContinuousLinearMap.id ℝ Y) := by
  let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) p.1
  let D₀ : Y→L[ℝ]Y := mfderiv IY IY (id : A→A) p.2
  have ha : ContMDiff IF IF ∞ (φ.action g) := φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hm : (show (F×Y)→L[ℝ](F×Y) from mfderiv IZ IZ (Prod.map (φ.action g) (id : A→A)) p)=
      L.prodMap D₀ := mfderiv_prodMap (ha.mdifferentiableAt (by simp)) (mdifferentiableAt_id (I:=IY))
  have hD₀ : D₀=ContinuousLinearMap.id ℝ Y := mfderiv_id
  rw [hD₀] at hm
  rw [modelWithCornersSelf_prod]
  exact hm

/-- Invariance in actual level charts (the specific same smooth
action as the original level's restriction). -/
theorem actual_native_vector_band_mixed_form_invariant
    (σ : Form (F×Y) N 2) (φ : SmoothAction D G F Z)
    (hσ : ∀ g : G, Form.pullback (E:=F×Y) (actualConstantClockAction (A:=A) φ g) σ=σ)
    (t : A) (η : Y) (g : G) (z : Z) (u : F) :
    let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) z
    Form.eval₁ (actualNativeVectorBandMixedForm σ t η) (φ.action g z) (L u)=
      Form.eval₁ (actualNativeVectorBandMixedForm σ t η) z u := by
  let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) z
  let a := actualConstantClockAction (A:=A) φ g
  let p : N := (z,t)
  let T : (F×Y)→L[ℝ](F×Y) := mfderiv IZ IH a p
  have hT : T=L.prodMap (ContinuousLinearMap.id ℝ Y) := actual_constant_clock_action_mfderiv φ g p
  have hU : T (u,0)=(L u,0) := by rw [hT]; rfl
  have hV : T (0,η)=(0,η) := by rw [hT]; exact Prod.ext (map_zero L) rfl
  have h := actual_native_vector_band_pullback_eval a σ p (u,0) (0,η)
  change Form.eval₂ (Form.pullback (E:=F×Y) a σ) p (u,0) (0,η)=
    Form.eval₂ σ (φ.action g z,t) (T (u,0)) (T (0,η)) at h
  have hCov : Form.pullback (E:=F×Y) a σ=σ := hσ g
  rw [hCov,hU,hV] at h
  dsimp only
  rw [actual_native_vector_band_mixed_form_eval,actual_native_vector_band_mixed_form_eval]
  exact h.symm
end Invariance

section Axes
variable {I D G F Z : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {A : Opens (I→ℝ)}
local notation "IF" => 𝓘(ℝ,F)
local notation "N" => Z×A
local notation "Y" => I→ℝ

/-- The actual compact regular level's normalized connections come
from the actual mixed symplectic coefficients. Their normalization
uses the genuine true signed Hamiltonian equation for each axis. -/
theorem actual_native_vector_band_connection_from_hamiltonian
    (σ : Form (F×Y) N 2) (hSm : σ.IsSmooth) (φ : SmoothAction D G F Z)
    (hInv : ∀ g : G, Form.pullback (E:=F×Y) (actualConstantClockAction (A:=A) φ g) σ=σ)
    (X : I→D)
    (hHam : ∀ (p : N) (v : F×Y) (i : I), Form.eval₂ σ p (φ.fundamental (X i) p.1,0) v=v.2 i)
    (t : A) :
    ∃ α : I→Form F Z 1,
      (∀ j z u, Form.eval₁ (α j) z u=Form.eval₂ σ (z,t) (u,0) (0,Pi.single j (1:ℝ))) ∧
      (∀ j, (α j).IsSmooth) ∧
      (∀ j i (z : Z), Form.eval₁ (α j) z (φ.fundamental (X i) z)=(Pi.single j (1:ℝ) : Y) i) ∧
      (∀ j (g : G) z (u : F),
        let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) z
        Form.eval₁ (α j) (φ.action g z) (L u)=Form.eval₁ (α j) z u) := by
  let α : I→Form F Z 1 := fun j => actualNativeVectorBandMixedForm σ t (Pi.single j (1:ℝ))
  refine ⟨α,fun j z u => actual_native_vector_band_mixed_form_eval σ t _ z u,
    fun j => actual_native_vector_band_mixed_form_smooth σ hSm t _,
    fun j i z => ?_,fun j g z u => actual_native_vector_band_mixed_form_invariant σ φ hInv t _ g z u⟩
  rw [show α j=actualNativeVectorBandMixedForm σ t (Pi.single j (1:ℝ)) from rfl,
    actual_native_vector_band_mixed_form_eval]
  exact hHam (z,t) (0,Pi.single j (1:ℝ)) i
end Axes

#print axioms actual_constant_clock_action_mfderiv
#print axioms actual_native_vector_band_mixed_form_invariant
#print axioms actual_native_vector_band_connection_from_hamiltonian
end CannasHarness.Smooth.Ch30BookCircle
