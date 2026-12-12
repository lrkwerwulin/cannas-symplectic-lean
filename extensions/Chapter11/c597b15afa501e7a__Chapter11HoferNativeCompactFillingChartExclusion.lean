import CannasHarness.Chapter11HoferNativeBishopCountableBudgetSuppliesHolder

/-! Only a genuinely embedded compact filling is used to exclude
a different sheet entering the same target-chart buffer. The bad
nearby target set is the actual closed image of the far filling
compacts, not an assumption on inverse chart coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
variable {M : Type*} [TopologicalSpace M]

def nativeHoferFarFillingImage (ι : P→M) (K : Set P) (c : P) (height s : ℝ) : Set (ℝ×M) :=
  (fun k=>(height,ι k)) '' (K \ ball c s)

structure NativeHoferCompactFillingExclusion (Q : OpenPartialHomeomorph W (ℝ×M))
    (ι : P→M) (K : Set P) (c : P) (height s δ : ℝ) : Prop where
  radius_pos : 0<δ
  radius_lt : δ<s
  inside_source : closedBall (0:W) δ⊆Q.source
  away : ∀ z∈closedBall (0:W) δ,Q z∉nativeHoferFarFillingImage ι K c height s

theorem actual_native_hofer_compact_filling_excluding_chart_buffer [T2Space M]
    (Q : OpenPartialHomeomorph W (ℝ×M)) (ι : P→M) (K : Set P) (c : P) (height s : ℝ)
    (hs : 0<s) (hc : c∈K) (hK : IsCompact K) (hι : ContinuousOn ι K) (hInj : InjOn ι K)
    (h0 : (0:W)∈Q.source) (hCenter : Q 0=(height,ι c)) :
    ∃ δ : ℝ,NativeHoferCompactFillingExclusion Q ι K c height s δ := by
  let A := nativeHoferFarFillingImage ι K c height s
  have hA : IsCompact A := by
    exact (hK.diff isOpen_ball).image_of_continuousOn (continuousOn_const.prodMk (hι.mono sdiff_subset))
  have hQ0 : Q (0:W)∉A := by
    rintro ⟨k,⟨hk,hfar⟩,hEq⟩
    have hSame : ι k=ι c := congrArg Prod.snd (hEq.trans hCenter)
    exact hfar ((hInj hk hc hSame).symm ▸ mem_ball_self hs)
  have hPre : Q ⁻¹' Aᶜ∈𝓝 (0:W) :=
    (Q.continuousAt h0).preimage_mem_nhds (hA.isClosed.isOpen_compl.mem_nhds hQ0)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem (Q.open_source.mem_nhds h0) hPre)
  let δ := min (ε/2) (s/2)
  have hδ : 0<δ := lt_min (half_pos hε) (half_pos hs)
  have hCross : closedBall (0:W) δ⊆Q.source∩Q ⁻¹' Aᶜ :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hBall
  exact ⟨δ,hδ,(min_le_right _ _).trans_lt (half_lt_self hs),
    fun _ hz=>(hCross hz).1,fun z hz=>(hCross hz).2⟩

theorem NativeHoferCompactFillingExclusion.actual_local_inverse_lift
    {Q : OpenPartialHomeomorph W (ℝ×M)} {ι : P→M} {K : Set P} {c : P} {height s δ : ℝ}
    (h : NativeHoferCompactFillingExclusion Q ι K c height s δ)
    (hSource : Q.source=ball (0:W) s)
    (hSlice : ∀ w∈ball (0:P) s,Q (w,0)=(height,ι (c+w)))
    (k : P) (hk : k∈K) (hy : (height,ι k)∈Q.target)
    (hsmall : Q.symm (height,ι k)∈closedBall (0:W) δ) :
    k-c∈ball (0:P) s ∧ Q.symm (height,ι k)=(k-c,0) := by
  let z := Q.symm (height,ι k)
  have hz : Q z=(height,ι k) := Q.right_inv hy
  have hkNear : k∈ball c s := by
    by_contra hh
    exact h.away z hsmall ⟨k,⟨hk,hh⟩,hz.symm⟩
  have hLocal : k-c∈ball (0:P) s := mem_ball_zero_iff.mpr (by
    rw [←dist_eq_norm]
    exact mem_ball.mp hkNear)
  have hPair : (k-c,0)∈Q.source := by
    rw [hSource,mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    exact mem_ball_zero_iff.mp hLocal
  have hEq : Q (k-c,0)=(height,ι k) := by
    refine (hSlice _ hLocal).trans (congrArg (fun x=>(height,ι x)) ?_)
    abel
  exact ⟨hLocal,hEq ▸ Q.left_inv hPair⟩

#print axioms actual_native_hofer_compact_filling_excluding_chart_buffer
#print axioms NativeHoferCompactFillingExclusion.actual_local_inverse_lift
end CannasHarness.Smooth.Ch11HoferNativeBoundary
