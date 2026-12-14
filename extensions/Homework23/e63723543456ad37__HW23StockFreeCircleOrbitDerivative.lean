import CannasHarness.HW23ActualFreeOrbitHaarConnection
import CannasHarness.Chapter30ActualFiniteNativeTransverseSlice

/-! The original free S¹ orbit has injective native derivative in the
stock sphere model. The input is the already-verified actual radian
velocity, not a supplied angular jet or a Hamiltonian moment rank. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
noncomputable section
open Set Function Bundle
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth.Ch30FiniteStabilizerChart

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [MulAction Circle M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold IM ∞ M] in
theorem hw23StockCircle_jet_on_radian_velocity
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : M) :
    actualNativeOrbitJet (G:=Circle) (D:=SD) (E:=E) p
      (mfderiv IR IC Circle.exp 0 (1:ℝ)) = circleOrbitField IM M p := by
  let A : Circle → M := fun g => g • p
  have hA : ContMDiff IC IM ∞ A := h.comp (contMDiff_id.prodMk contMDiff_const)
  have hExp : ContMDiff IR IC ∞ Circle.exp := contMDiff_circleExp
  have e : Circle.exp (0:ℝ) = 1 := by simp
  have hD := mfderiv_comp_apply_of_eq (I := IR) (I' := IC) (I'' := IM)
    (x := (0:ℝ)) (f := Circle.exp) (g := A)
    (hA.mdifferentiableAt (by simp)) (hExp.mdifferentiableAt (by simp))
    e (1:ℝ)
  exact hD.symm

theorem hw23StockCircle_jet_injective_of_free
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : M)
    (hf : ∀ g : Circle, g • p = p → g = 1) :
    Injective (actualNativeOrbitJet (G:=Circle) (D:=SD) (E:=E) p) := by
  let v : SD := mfderiv IR IC Circle.exp 0 (1:ℝ)
  let L : SD →L[ℝ] E := actualNativeOrbitJet (G:=Circle) (D:=SD) (E:=E) p
  have hv : L v ≠ 0 := by
    rw [show L v = circleOrbitField IM M p from hw23StockCircle_jet_on_radian_velocity h p]
    exact hw23ActualRadianOrbitField_ne_zero_of_free h p hf
  have hv' : v ≠ 0 := by
    intro he
    apply hv
    rw [he,map_zero]
  have hdim : Module.finrank ℝ SD = 1 := by simp
  have hsp : ∀ u : SD, ∃ r : ℝ, r • v = u :=
    (finrank_eq_one_iff_of_nonzero' v hv').mp hdim
  intro u w huw
  obtain ⟨r,hr⟩ := hsp u
  obtain ⟨s,hs⟩ := hsp w
  change L u = L w at huw
  rw [← hr,← hs,L.map_smul,L.map_smul] at huw
  have hrs := smul_left_injective ℝ hv huw
  exact hr.symm.trans (hrs ▸ hs)

#print axioms hw23StockCircle_jet_on_radian_velocity
#print axioms hw23StockCircle_jet_injective_of_free

end CannasHarness.HW23
