import CannasHarness.Chapter26ActualSOTranslatedCayleyManifold

open Set Matrix
open CannasHarness.Smooth.Ch26Orthogonal
open scoped ContDiff Matrix.Norms.Operator Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => (Matrix.specialOrthogonalGroup n ℝ)
local notation "S" => ActualSkew n

example (A : S) : A.valᵀ = -A.val := A.2

theorem raw_SO_actual_native_translated_manifold :
    letI : ChartedSpace S G := actualSOTranslatedCayleyAtlas n
    IsManifold (𝓘(ℝ, S)) ∞ G ∧
      atlas S G = Set.range (soTranslatedCayleyChart (n := n)) ∧
      ∀ g : G, g ∈ (chartAt S g).source ∧
        chartAt S g g = 0 ∧ (chartAt S g).symm 0 = g := by
  letI : ChartedSpace S G := actualSOTranslatedCayleyAtlas n
  exact ⟨actualSOTranslatedCayleyManifold n,rfl,fun g =>
    ⟨soTranslatedCayleyChart_mem_center g,soTranslatedCayleyChart_center_zero g,
      soTranslatedCayleyChart_zero_center g⟩⟩

theorem raw_SO_actual_overlap_map (g h : G) (A : S)
    (hA : A ∈ ((soTranslatedCayleyChart g).symm.trans (soTranslatedCayleyChart h)).source) :
    let Q := (h⁻¹*g).val*((1+A.val)*(1-A.val)⁻¹)
    IsUnit (1-A.val).det ∧ IsUnit (Q+1).det ∧
      (((soTranslatedCayleyChart g).symm.trans (soTranslatedCayleyChart h)) A).val =
        (Q-1)*(Q+1)⁻¹ := by
  obtain ⟨hs,hd⟩ := soCayleyOverlap_exact_domains g h A hA
  exact ⟨hs,hd,soCayleyOverlap_actual_formula g h A hA⟩

theorem raw_SO_actual_overlaps_smooth_both_directions (g h : G) :
    let E := (soTranslatedCayleyChart g).symm.trans (soTranslatedCayleyChart h)
    ContDiffOn ℝ ∞ E E.source ∧ ContDiffOn ℝ ∞ E.symm E.target := by
  dsimp
  refine ⟨soCayleyOverlap_smooth g h,?_⟩
  exact soCayleyOverlap_smooth h g

theorem raw_SO_matrix_readout_smooth_in_every_chart (g : G) (A : S)
    (hA : A ∈ (soTranslatedCayleyChart g).target) :
    ContDiffAt ℝ ∞ (fun B : S => ((soTranslatedCayleyChart g).symm B).val) A :=
  soTranslatedCayleyChart_ambient_parametrization_smooth g A hA

#print axioms raw_SO_actual_native_translated_manifold
#print axioms raw_SO_actual_overlap_map
#print axioms raw_SO_actual_overlaps_smooth_both_directions
#print axioms raw_SO_matrix_readout_smooth_in_every_chart
