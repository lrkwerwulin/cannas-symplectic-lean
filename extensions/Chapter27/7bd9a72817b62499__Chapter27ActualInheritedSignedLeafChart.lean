import CannasHarness.Chapter27ActualRelativeProjectionIFT
import CannasHarness.Chapter27ActualProjectionLeafChart
import CannasHarness.Chapter27ActualOriginalLeafSignedAxis

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf

section Predicate
variable {Q : Type*} [TopologicalSpace Q]

/-- Actual inherited-topology signed height model. No differentiable
structure on Q is introduced here. Both finite signed dimensions are
not one, as needed for connected signed-normal level slices. -/
def HasInheritedSignedHeightChart (f : Q → ℝ) (p : Q) : Prop :=
  ∃ (K Wm Wp : Type)
    (aK : NormedAddCommGroup K) (am : NormedAddCommGroup Wm) (ap : NormedAddCommGroup Wp),
    letI := aK
    letI := am
    letI := ap
    ∃ (sK : NormedSpace ℝ K) (sm : NormedSpace ℝ Wm) (sp : NormedSpace ℝ Wp),
      letI := sK
      letI := sm
      letI := sp
      FiniteDimensional ℝ Wm ∧ FiniteDimensional ℝ Wp ∧
      Module.finrank ℝ Wm ≠ 1 ∧ Module.finrank ℝ Wp ≠ 1 ∧
      ∃ d : OpenPartialHomeomorph Q (K × (Wm × Wp)),
        p∈d.source ∧ d p=0 ∧
        ∀ q∈d.source, f q=f p + ‖(d q).2.2‖^2 - ‖(d q).2.1‖^2
end Predicate

section Construction
variable {E : Type} {Y M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Construct the actual chart on the literal fixed-value subtype.
The *same* negative and positive normed models from the original
ambient Hessian are kept, with no assumed topology on the level and
no supplied implicit graph or independent quadratic expression. -/
theorem actual_relative_signed_chart_on_original_inherited_leaf
    (P : M → Y) (hP : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ P)
    (f : M → ℝ) (p : M)
    (hChart : HasNativeConstrainedSignedCriticalChart (E := E) P f p) :
    HasInheritedSignedHeightChart
      (fun q : {q : M // P q=P p} => f (q : M)) ⟨p,rfl⟩ := by
  obtain ⟨F,Wm,Wp,aF,aP,sF,sP,fdm,fdp,hNm,hNp,e,hpe,he0,_he,hei,hRank,hQ⟩ := hChart
  letI : FiniteDimensional ℝ Wm := fdm
  letI : FiniteDimensional ℝ Wp := fdp
  letI : CompleteSpace Wm := FiniteDimensional.complete ℝ Wm
  letI : CompleteSpace Wp := FiniteDimensional.complete ℝ Wp
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let P' := P ∘ e.symm
  let A := fderiv ℝ P' 0
  let K := LinearMap.ker (A.comp (ContinuousLinearMap.inl ℝ F (Wm × Wp))).toLinearMap
  have h0 : (0 : F × (Wm × Wp))∈e.target := by simpa only [he0] using e.map_source hpe
  have hb : e.symm (0 : F × (Wm × Wp))=p := he0 ▸ e.left_inv hpe
  have hP' : ContDiffOn ℝ ∞ P' e.target := (hP.comp_contMDiffOn hei).contDiffOn
  obtain ⟨a,ha,ha0,hPa,hZa⟩ :=
    actual_relative_constraint_projection_chart P' e.target e.open_target h0 hP' hRank
  let e' := e.trans a
  have heP : p∈e'.source := ⟨hpe,by change e p∈a.source; rw [he0]; exact ha⟩
  have he00 : e' p=0 := (congrArg a he0).trans ha0
  have hProj (q : M) (hq : q∈e'.source) : P q=P p ↔ (e' q).1=0 := by
    change P q=P p ↔ (a (e q)).1=0
    rw [hPa]
    change P q=P p ↔ P (e.symm (e q))-P (e.symm 0)=0
    rw [e.left_inv hq.1,hb]
    exact sub_eq_zero.symm
  obtain ⟨d,hd,_hdt,hdf⟩ := actual_projection_ambient_to_inherited_leaf P p e' hProj
  refine ⟨K,Wm,Wp,inferInstance,aF,aP,inferInstance,sF,sP,fdm,fdp,hNm,hNp,d,?_,?_,?_⟩
  · rw [hd]
    exact heP
  · exact (hdf ⟨p,rfl⟩).trans (congrArg Prod.snd he00)
  · intro q hq
    have hqa : (q : M)∈e'.source := by
      rw [hd] at hq
      exact hq
    have hqE : (q : M)∈e.source := hqa.1
    have hSame : (d q).2 = (e (q : M)).2 :=
      (congrArg Prod.snd (hdf q)).trans (hZa (e (q : M)))
    change f (q : M)=f p + ‖(d q).2.2‖^2 - ‖(d q).2.1‖^2
    rw [hSame]
    exact hQ (q : M) hqE q.property

end Construction

#print axioms actual_relative_signed_chart_on_original_inherited_leaf
end CannasHarness.Smooth.Ch27ActualRegularLeaf
