import CannasHarness.Chapter24ActualWeightedMatchedSmooth
import CannasHarness.Chapter24ActualWeightedMatchedPivotQuotients
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Cannas da Silva §24.5, printed pp. 150–151. The genuine weighted
transition at an arbitrary common point of two independently chosen
centered affine balls, hitting the specified target representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000

noncomputable section
open Set Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedChosenPivotOverlap

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedCrossPivotStabilizer Chapter24ActualWeightedPivotInverse
  Chapter24ActualWeightedMatchedPivot Chapter24ActualWeightedMatchedPivotQuotients
  Chapter24ActualWeightedMatchedSmooth

variable {n : ℕ}

/-- The true stabilizer of any point in a separating ball is a subgroup
of the center stabilizer, acting by the same original rotations. -/
theorem actualWeightedAffineStabilizer_le_of_mem_ball (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r)
    (x : Transverse i) (hx : x ∈ Metric.ball v r) :
    actualWeightedAffineStabilizer w i x ≤ actualWeightedAffineStabilizer w i v := by
  intro g hg
  apply hsep g x hx
  rw [(actualWeightedAffineStabilizer_mem w i x g).mp hg]
  exact hx

private theorem residualRotation_contDiff (w : Fin n → ℕ) (i : Fin n) (g : Residual w i) :
    ContDiff ℂ ∞ (residualScale w i g) := by
  apply contDiff_pi.2
  intro t
  exact contDiff_const.mul (contDiff_apply ℂ ℂ t)

private def residualRotationHomeo (w : Fin n → ℕ) (i : Fin n) (g : Residual w i) :
    Transverse i ≃ₜ Transverse i where
  toFun := residualScale w i g
  invFun := residualScale w i g⁻¹
  left_inv x := by
    have h := (residualAction w i).mul_smul g⁻¹ g x
    change residualScale w i (g⁻¹*g) x =
      residualScale w i g⁻¹ (residualScale w i g x) at h
    rw [inv_mul_cancel] at h
    exact h.symm.trans ((residualAction w i).one_smul x)
  right_inv x := by
    have h := (residualAction w i).mul_smul g g⁻¹ x
    change residualScale w i (g*g⁻¹) x =
      residualScale w i g (residualScale w i g⁻¹ x) at h
    rw [mul_inv_cancel] at h
    exact h.symm.trans ((residualAction w i).one_smul x)
  continuous_toFun := (residualRotation_contDiff w i g).continuous
  continuous_invFun := (residualRotation_contDiff w i g⁻¹).continuous

private theorem residualRotation_commute (w : Fin n → ℕ) (i : Fin n)
    (g h : Residual w i) (x : Transverse i) :
    residualScale w i g (residualScale w i h x) =
      residualScale w i h (residualScale w i g x) := by
  have h₁ : residualScale w i (g*h) x =
      residualScale w i g (residualScale w i h x) := (residualAction w i).mul_smul g h x
  have h₂ : residualScale w i (h*g) x =
      residualScale w i h (residualScale w i g x) := (residualAction w i).mul_smul h g x
  rw [mul_comm g h] at h₁
  exact h₁.symm.trans h₂

private theorem residualRotation_stabilizer_eq (w : Fin n → ℕ) (i : Fin n)
    (g : Residual w i) (x : Transverse i) :
    actualWeightedAffineStabilizer w i x =
      actualWeightedAffineStabilizer w i (residualScale w i g x) := by
  apply SetLike.ext
  intro h
  rw [actualWeightedAffineStabilizer_mem,actualWeightedAffineStabilizer_mem,
    residualRotation_commute w i h g x]
  exact (residualRotationHomeo w i g).injective.eq_iff.symm

/-- The local inverse pair is between raw open subsets of two given
balls. Each stabilizer is for the chosen representative, with its
actual subgroup inclusion into the old ball chart's center group. -/
structure ActualWeightedChosenPivotOverlap (w : Fin n → ℕ) (i j : Fin n)
    (v : Transverse i) (u : Transverse j) (r s : ℝ)
    (x : Transverse i) (y : Transverse j) where
  map : OpenPartialHomeomorph (Transverse i) (Transverse j)
  phase : Residual w j
  groupEquiv : actualWeightedAffineStabilizer w i x ≃* actualWeightedAffineStabilizer w j y
  groupEquiv_units : ∀ g, (groupEquiv g).val.val = g.val.val
  left_stabilizer_le : actualWeightedAffineStabilizer w i x ≤ actualWeightedAffineStabilizer w i v
  right_stabilizer_le : actualWeightedAffineStabilizer w j y ≤ actualWeightedAffineStabilizer w j u
  source_point : x ∈ map.source
  target_point_eq : map x = y
  source_ball : map.source ⊆ Metric.ball v r
  target_ball : map.target ⊆ Metric.ball u s
  forward_eq : ∀ a, map a = residualScale w j phase (actualWeightedPivotForward w i j x a)
  reverse_eq : ∀ b, map.symm b = actualWeightedPivotReverse w i j x (residualScale w j phase⁻¹ b)
  forward_smooth : ContDiffOn ℂ ∞ (map : Transverse i → Transverse j) map.source
  reverse_smooth : ContDiffOn ℂ ∞ (map.symm : Transverse j → Transverse i) map.target
  invariant_source : ∀ g : actualWeightedAffineStabilizer w i x,
    MapsTo (residualScale w i g.val) map.source map.source
  invariant_target : ∀ h : actualWeightedAffineStabilizer w j y,
    MapsTo (residualScale w j h.val) map.target map.target
  equivariant_forward : ∀ (g : actualWeightedAffineStabilizer w i x) (a : Transverse i),
    map (residualScale w i g.val a) = residualScale w j (groupEquiv g).val (map a)
  equivariant_reverse : ∀ (h : actualWeightedAffineStabilizer w j y) (b : Transverse j),
    b ∈ map.target →
    map.symm (residualScale w j h.val b) =
      residualScale w i (groupEquiv.symm h).val (map.symm b)
  source_orbit_separates : ∀ (g : Residual w i) (a : Transverse i), a ∈ map.source →
    residualScale w i g a ∈ map.source → g ∈ actualWeightedAffineStabilizer w i x
  target_orbit_separates : ∀ (h : Residual w j) (b : Transverse j), b ∈ map.target →
    residualScale w j h b ∈ map.target → h ∈ actualWeightedAffineStabilizer w j y
  same_projective : ∀ a ∈ map.source,
    complexQuotientMk w (sliceVector i a) = complexQuotientMk w (sliceVector j (map a))

theorem actualWeightedChosenPivotOverlap_exists (w : Fin n → ℕ) (i j : Fin n)
    (hji : j ≠ i) (hi : 0 < w i) (hj : 0 < w j)
    (v : Transverse i) (u : Transverse j) (r s : ℝ)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hD : ActualWeightedResidualBallSeparates w j u s)
    (x : Transverse i) (y : Transverse j)
    (hx : x ∈ Metric.ball v r) (hy : y ∈ Metric.ball u s)
    (hq : complexQuotientMk w (sliceVector i x) = complexQuotientMk w (sliceVector j y)) :
    Nonempty (ActualWeightedChosenPivotOverlap w i j v u r s x y) := by
  have hxj : (sliceVector i x).val j ≠ 0 := by
    apply (mem_coordinatePatch_mk_iff w j (sliceVector i x)).1
    rw [hq]
    exact (mem_coordinatePatch_mk_iff w j (sliceVector j y)).2 (by simp)
  let z := actualWeightedPivotForward w i j x x
  obtain ⟨r₀,hr₀,hxsep⟩ := actualWeightedResidualBall_exists w i hi x
  obtain ⟨s₀,hs₀,hzsep⟩ := actualWeightedResidualBall_exists w j hj z
  obtain ⟨m₀⟩ := actualWeightedMatchedPivot_exists w i j hji hi hj x hxj r₀ s₀ hr₀ hs₀
  obtain ⟨m,_,_,hF,hG⟩ := actualWeightedMatchedPivot_smooth_refinement w i j hi hj x hxj r₀ s₀ m₀
  have hmx : m.map x = z := congrFun m.forward_eq x
  have hq' := actualWeightedMatchedPivot_projective_eq w i j hi hj x hxj r₀ s₀ m x m.source_center
  rw [hmx] at hq'
  have hS : slicePoint w j y = slicePoint w j z := Subtype.ext (hq.symm.trans hq')
  obtain ⟨g,hg⟩ := (slicePoint_eq_iff w j y z).1 hS
  let A := residualRotationHomeo w j g
  have hzY : A z = y := hg
  have hGroup : actualWeightedAffineStabilizer w j z = actualWeightedAffineStabilizer w j y := by
    rw [← hg]
    exact residualRotation_stabilizer_eq w j g z
  let E₀ := actualWeightedCrossPivotStabilizerEquiv w i j hj x hxj
  let E := E₀.trans (MulEquiv.subgroupCongr hGroup)
  have hEval (a : actualWeightedAffineStabilizer w i x) :
      (E a).val = (E₀ a).val := rfl
  let e := m.map.transHomeomorph A
  have heX : e x = y := by
    change A (m.map x) = y
    rw [hmx,hzY]
  have heCov (a : actualWeightedAffineStabilizer w i x) (b : Transverse i) :
      e (residualScale w i a.val b) = residualScale w j (E a).val (e b) := by
    change residualScale w j g (m.map (residualScale w i a.val b)) =
      residualScale w j (E a).val (residualScale w j g (m.map b))
    rw [m.equivariant_forward a b,hEval]
    exact residualRotation_commute w j g (E₀ a).val (m.map b)
  have hiLe := actualWeightedAffineStabilizer_le_of_mem_ball w i v r hC x hx
  have hjLe := actualWeightedAffineStabilizer_le_of_mem_ball w j u s hD y hy
  let U := (e.source ∩ e ⁻¹' Metric.ball u s) ∩ Metric.ball v r
  have hU : IsOpen U := (e.isOpen_inter_preimage Metric.isOpen_ball).inter Metric.isOpen_ball
  have hxU : x ∈ U := by
    refine ⟨⟨m.source_center,?_⟩,hx⟩
    change e x ∈ Metric.ball u s
    simpa only [heX] using hy
  let f := e.restrOpen U hU
  have hfS : f.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr (fun b hb => (hb : b ∈ U).1.1)
  have hfSM : f.source ⊆ m.map.source := fun b hb => (hfS ▸ hb : b ∈ U).1.1
  have hfSB : f.source ⊆ Metric.ball v r := fun b hb => (hfS ▸ hb : b ∈ U).2
  have hfTM : MapsTo A.symm f.target m.map.target := by
    intro b hb
    have hb' : b ∈ f '' f.source := by rwa [f.image_source_eq_target]
    obtain ⟨a,ha,rfl⟩ := hb'
    change A.symm (A (m.map a)) ∈ m.map.target
    rw [A.symm_apply_apply]
    exact m.map.map_source (hfSM ha)
  have hfTB : f.target ⊆ Metric.ball u s := by
    intro b hb
    have hb' : b ∈ f '' f.source := by rwa [f.image_source_eq_target]
    obtain ⟨a,ha,rfl⟩ := hb'
    exact (hfS ▸ ha : a ∈ U).1.2
  have hfI : ∀ k : actualWeightedAffineStabilizer w i x,
      MapsTo (residualScale w i k.val) f.source f.source := by
    rw [hfS]
    intro k b hb
    refine ⟨⟨m.invariant_source k hb.1.1,?_⟩,
      actualWeightedResidualBall_stabilizer_mapsTo w i hi v r ⟨k.val,hiLe k.property⟩ hb.2⟩
    change e (residualScale w i k.val b) ∈ Metric.ball u s
    rw [heCov]
    exact actualWeightedResidualBall_stabilizer_mapsTo w j hj u s
      ⟨(E k).val,hjLe (E k).property⟩ hb.1.2
  have hfCov (k : actualWeightedAffineStabilizer w i x) (b : Transverse i) :
      f (residualScale w i k.val b) = residualScale w j (E k).val (f b) := heCov k b
  have hRev (h : actualWeightedAffineStabilizer w j y) (b : Transverse j) (hb : b ∈ f.target) :
      residualScale w j h.val b ∈ f.target ∧
      f.symm (residualScale w j h.val b) = residualScale w i (E.symm h).val (f.symm b) := by
    let a := f.symm b
    have ha : a ∈ f.source := f.map_target hb
    have hka := hfI (E.symm h) ha
    have hF' : f (residualScale w i (E.symm h).val a) = residualScale w j h.val b := by
      rw [hfCov,E.apply_symm_apply h,f.right_inv hb]
    refine ⟨hF' ▸ f.map_source hka,?_⟩
    rw [← hF',f.left_inv hka]
  have hfSmooth : ContDiffOn ℂ ∞ (f : Transverse i → Transverse j) f.source :=
    (residualRotation_contDiff w j g).comp_contDiffOn (hF.mono hfSM)
  have hgSmooth : ContDiffOn ℂ ∞ (f.symm : Transverse j → Transverse i) f.target :=
    hG.comp (residualRotation_contDiff w j g⁻¹).contDiffOn hfTM
  refine ⟨{ map := f
            phase := g
            groupEquiv := E
            groupEquiv_units := fun a => (congrArg Subtype.val (hEval a)).trans
              (actualWeightedCrossPivotStabilizerEquiv_val w i j hj x hxj a)
            left_stabilizer_le := hiLe
            right_stabilizer_le := hjLe
            source_point := hfS.symm ▸ hxU
            target_point_eq := heX
            source_ball := hfSB
            target_ball := hfTB
            forward_eq := ?_
            reverse_eq := ?_
            forward_smooth := hfSmooth
            reverse_smooth := hgSmooth
            invariant_source := hfI
            invariant_target := fun h b hb => (hRev h b hb).1
            equivariant_forward := hfCov
            equivariant_reverse := fun h b hb => (hRev h b hb).2
            source_orbit_separates := ?_
            target_orbit_separates := ?_
            same_projective := ?_ }⟩
  · intro a
    change residualScale w j g (m.map a) = _
    rw [m.forward_eq]
  · intro b
    change m.map.symm (residualScale w j g⁻¹ b) = _
    rw [m.reverse_eq]
  · intro k a ha hka
    exact hxsep k a (m.source_ball (hfSM ha)) (m.source_ball (hfSM hka))
  · intro h b hb hhb
    rw [← hGroup]
    apply hzsep h (A.symm b) (m.target_ball (hfTM hb))
    have q := m.target_ball (hfTM hhb)
    change residualScale w j g⁻¹ (residualScale w j h b) ∈ Metric.ball z s₀ at q
    rw [residualRotation_commute w j g⁻¹ h b] at q
    exact q
  · intro a ha
    have h₁ := actualWeightedMatchedPivot_projective_eq w i j hi hj x hxj r₀ s₀ m a (hfSM ha)
    have h₂ := (slicePoint_eq_iff w j (f a) (m.map a)).2 ⟨g,rfl⟩
    exact h₁.trans (congrArg Subtype.val h₂).symm

#print axioms actualWeightedAffineStabilizer_le_of_mem_ball
#print axioms actualWeightedChosenPivotOverlap_exists

end CannasHarness.Chapter24ActualWeightedChosenPivotOverlap
