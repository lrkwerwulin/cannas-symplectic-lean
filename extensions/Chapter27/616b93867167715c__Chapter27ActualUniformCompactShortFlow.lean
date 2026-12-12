import CannasHarness.Chapter27ActualNativePicardFlow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Filter Topology Manifold Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual native C¹ field used for curve uniqueness. -/
theorem native_field_contMDiff_one (V : SmoothVectorField E M) :
    ContMDiff IE (IE).tangent 1 (fun x => (⟨x,V.atPoint x⟩ : TangentBundle IE M)) :=
  V.smooth.of_le (by simp)

/-- Equality on an actual OPEN time interval from matching a genuine
value at any point of it, specialized to the original native field. -/
theorem actual_native_flow_eq_on_interval [T2Space M] (V : SmoothVectorField E M)
    (γ γ' : ℝ → M) (a b c : ℝ) (hc : c ∈ Ioo a b)
    (hγ : IsMIntegralCurveOn (I := IE) γ V.atPoint (Ioo a b))
    (hγ' : IsMIntegralCurveOn (I := IE) γ' V.atPoint (Ioo a b)) (h : γ c = γ' c) :
    EqOn γ γ' (Ioo a b) :=
  isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hc (native_field_contMDiff_one V) hγ hγ' h

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- Actual uniformly timed compact-machine short flow: finite subcover
of actual native Picard neighborhoods, minimum genuine signed time, and
original ODE uniqueness on every overlap. In particular the choice of
chart does NOT introduce discontinuities. No chart family or uniform
existence/continuity witness is assumed. -/
theorem exists_actual_uniform_compact_short_flow (V : SmoothVectorField E M) :
    ∃ e > (0 : ℝ), ∃ Φ : M × ℝ → M,
      ContinuousOn Φ (univ ×ˢ Ioo (-e) e) ∧ (∀ x, Φ (x,0) = x) ∧
      ∀ x, IsMIntegralCurveOn (I := IE) (fun t => Φ (x,t)) V.atPoint (Ioo (-e) e) := by
  classical
  by_cases inhabited : Nonempty M
  · choose W hW hpW d hd Γ hΓc hΓ0 hΓderiv using exists_actual_native_local_picard_flow V
    obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover W hW (fun p _ => mem_iUnion.mpr ⟨p,hpW p⟩)
    have hp (p : M) : ∃ q ∈ T, p ∈ W q := by
      simpa only [mem_iUnion,exists_prop] using hT (mem_univ p)
    choose q hqT hqp using hp
    obtain ⟨p⟩ := inhabited
    have heI : (T.image d).Nonempty := ⟨d (q p),Finset.mem_image.mpr ⟨q p,hqT p,rfl⟩⟩
    let e := (T.image d).min' heI
    have hmine : e ∈ T.image d := (T.image d).min'_mem heI
    obtain ⟨j,_hj,hje⟩ := Finset.mem_image.mp hmine
    have he : 0 < e := hje ▸ hd j
    have hle {x : M} (hx : x ∈ T) : e ≤ d x :=
      (T.image d).min'_le _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    let Φ : M × ℝ → M := fun z => Γ (q z.1) z
    have hsub {x : M} (hx : x ∈ T) : Ioo (-e) e ⊆ Ioo (-d x) (d x) :=
      Ioo_subset_Ioo (neg_le_neg (hle hx)) (hle hx)
    have hγ0 (x : M) : Φ (x,0) = x := hΓ0 _ x (hqp x)
    have hγ (x : M) : IsMIntegralCurveOn (I := IE)
        (fun t => Φ (x,t)) V.atPoint (Ioo (-e) e) :=
      (hΓderiv _ x (hqp x)).mono (hsub (hqT x))
    have h0 : (0 : ℝ) ∈ Ioo (-e) e := ⟨by linarith,he⟩
    have hAgree (i : M) (hi : i ∈ T) (z : M × ℝ) (hz : z ∈ W i ×ˢ Ioo (-e) e) :
        Φ z = Γ i z := by
      obtain ⟨x,t⟩ := z
      exact actual_native_flow_eq_on_interval V (fun s => Φ (x,s)) (fun s => Γ i (x,s))
        (-e) e 0 h0 (hγ x) ((hΓderiv _ x hz.1).mono (hsub hi))
        ((hγ0 x).trans (hΓ0 _ x hz.1).symm) hz.2
    refine ⟨e,he,Φ,?_,hγ0,hγ⟩
    intro z hz
    let i := q z.1
    let D := W i ×ˢ Ioo (-e) e
    have hD : IsOpen D := (hW i).prod isOpen_Ioo
    have hzD : z ∈ D := ⟨hqp z.1,hz.2⟩
    have hlocal : ContinuousOn (Γ i) D :=
      (hΓc i).mono (prod_mono_right (hsub (hqT z.1)))
    have hAgree' : Φ =ᶠ[𝓝 z] Γ i :=
      Filter.mem_of_superset (hD.mem_nhds hzD) fun y hy => hAgree i (hqT z.1) y hy
    exact (((hlocal z hzD).continuousAt (hD.mem_nhds hzD)).congr_of_eventuallyEq hAgree').continuousWithinAt
  · letI : IsEmpty M := not_nonempty_iff.mp inhabited
    refine ⟨1,zero_lt_one,Prod.fst,continuous_fst.continuousOn,fun _ => rfl,?_⟩
    intro x
    exact isEmptyElim x

#print axioms native_field_contMDiff_one
#print axioms actual_native_flow_eq_on_interval
#print axioms exists_actual_uniform_compact_short_flow
end CannasHarness.Smooth.Ch27NativeCompactFlow
