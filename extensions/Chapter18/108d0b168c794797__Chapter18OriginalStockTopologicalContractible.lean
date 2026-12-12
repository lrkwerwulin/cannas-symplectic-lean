import CannasHarness.Chapter18OriginalTopologicalContractionPrimitive
import Mathlib.Topology.Homotopy.Contractible

/-! The ordinary Mathlib ContractibleSpace and actual open-subtype
topological contraction agree, and the native geometric conclusion
uses that topology without a smooth-homotopy premise. -/

set_option autoImplicit false

open Set
open scoped Topology ContDiff Manifold

namespace CannasHarness.Smooth.Ch18PathPrimitive

open Ch18ActualFlowPreservation

variable {M : Type*} [TopologicalSpace M]

theorem actual_topological_contraction_iff_stock_contractible (U : Set M) :
    ContractibleSpace U ↔ ∃ (p : U) (F : unitInterval × U → U), ActualTopologicalContractionOn p F := by
  rw [contractible_iff_id_nullhomotopic]
  constructor
  · rintro ⟨p,⟨F⟩⟩
    let G := F.symm
    exact ⟨p,G,⟨map_continuous G,G.map_zero_left,G.map_one_left⟩⟩
  · rintro ⟨p,F,hF⟩
    let H : (ContinuousMap.const U p).Homotopy (ContinuousMap.id U) :=
      ⟨⟨F,hF.continuous⟩,hF.constant_at_zero,hF.identity_at_one⟩
    exact ⟨p,⟨H.symm⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Standard contractibility, original native closed one-form, and normalization
at any prescribed point of the actual open set. -/
theorem actual_stock_contractible_open_closed_one_form_primitive
    (a : Form E M 1) (haS : a.IsSmooth) (haC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) [ContractibleSpace U] (q : U) :
    ∃ H : M → ℝ, ContMDiffOn IE IR ∞ H U ∧ H q = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace IE x, mfderiv IE IR H x v = a x ![v] := by
  obtain ⟨p,F,hF⟩ := (actual_topological_contraction_iff_stock_contractible U).mp inferInstance
  obtain ⟨G,hGS,_,hGD⟩ := actual_topologically_contracted_open_closed_one_form_primitive a haS haC hU hF
  let H : M → ℝ := G - fun _ => G q
  have hHS : ContMDiffOn IE IR ∞ H U := actual_native_real_linear_pair_smoothOn
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) hGS contMDiffOn_const
  refine ⟨H,hHS,sub_self _,fun x hx v => ?_⟩
  let dG : E →L[ℝ] ℝ := mfderiv IE IR G x
  let dC : E →L[ℝ] ℝ := mfderiv IE IR (fun _ : M => G q) x
  have hmd := (hGS.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hEq : (mfderiv IE IR H x : E →L[ℝ] ℝ) = dG - dC :=
    mfderiv_sub hmd (mdifferentiableAt_const (I:=IE) (I':=IR))
  have hz : dC = 0 := mfderiv_const
  have hR : dG - dC = dG :=
    (congrArg (fun D : E →L[ℝ] ℝ => dG - D) hz).trans (sub_zero dG)
  exact (DFunLike.congr_fun (hEq.trans hR) v).trans (hGD x hx v)

/-- The stock typeclass version also applies with the actual open manifold as
the source, so that no ambient extension of its symplectic data is involved. -/
theorem actual_stock_contractible_manifold_hamiltonian_of_preserving_germs
    [ContractibleSpace M] (w : SymplecticForm E M)
    (X : (x : M) → TangentSpace IE x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ × M → M) (T : Set ℝ) (V : Set M),
      x ∈ V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    (q : M) :
    ∃ H : M → ℝ, ContMDiff IE IR ∞ H ∧ H q = 0 ∧
      ∀ x : M, ∀ v : TangentSpace IE x,
        Form.eval₂ w.form x (X x) v = mfderiv IE IR H x v := by
  letI : ContractibleSpace (univ : Set M) := (Homeomorph.Set.univ M).contractibleSpace
  have hCover : ActualOriginalLocalFlowCover X := by
    intro x
    obtain ⟨Φ,T,V,hx,h,_⟩ := hLocal x
    exact ⟨Φ,T,V,hx,h⟩
  obtain ⟨H,hS,h0,hD⟩ := actual_stock_contractible_open_closed_one_form_primitive
    (actualOriginalLeftContraction w X) (actual_local_flow_cover_contraction_smooth w X hCover)
      (actual_preserving_local_flow_cover_contraction_closed w X hLocal) isOpen_univ ⟨q,mem_univ q⟩
  exact ⟨H,contMDiffOn_univ.mp hS,h0,fun x v =>
    (actualOriginalLeftContraction_eval w X x v).symm.trans (hD x (mem_univ x) v).symm⟩

#print axioms actual_topological_contraction_iff_stock_contractible
#print axioms actual_stock_contractible_open_closed_one_form_primitive
#print axioms actual_stock_contractible_manifold_hamiltonian_of_preserving_germs

end CannasHarness.Smooth.Ch18PathPrimitive
