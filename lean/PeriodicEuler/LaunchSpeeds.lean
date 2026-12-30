-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.InitialFans
public import PeriodicEuler.ShockSpeed
public import PeriodicEuler.FreeFlight

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PeriodicEuler
namespace LaunchSpeeds

open PrefixLink.CrossingGeometry Family InitialFans FreeFlight
open scoped Classical
set_option autoImplicit false

/-! A label is an occurrence in spatial order. Equal pieces of a split
wave have distinct labels and share the state at their common edge. -/

structure Front where
  x : ℝ
  left : State
  right : State
  wave : Family × ℝ

def characteristic (G : Gas) (a : Family) (y : State) : ℝ :=
  match a with
  | slow => -G.soundSpeed y
  | contact => 0
  | fast => G.soundSpeed y

/-- The pressure/velocity secant for shocks and the arithmetic mean
of the signed characteristic speeds for rarefaction pieces. -/
def Front.nominal (G : Gas) (f : Front) : ℝ :=
  if f.wave.1 = contact then 0
  else if f.wave.2 < 0 then ShockSpeed.actual f.left f.right
  else (characteristic G f.wave.1 f.left + characteristic G f.wave.1 f.right) / 2

/-- Include the strict endpoint inequalities in the perturbation test.
The order of the endpoints reverses at a shock. -/
def Front.interval (G : Gas) (f : Front) : Set ℝ :=
  let l := characteristic G f.wave.1 f.left
  let r := characteristic G f.wave.1 f.right
  if f.wave.2 < 0 then Ioo r l else Ioo l r

def Front.Fits (G : Gas) (f : Front) (v : ℝ) : Prop :=
  if f.wave.1 = contact then v = 0 else v ∈ f.interval G

variable {G : Gas} {b l r u : State} {Ω : Set State} {ε J v w : ℝ}
  {f g : Front} {s t : List Front}

/-- The solver supplies this on a common ball for all mesh sizes. -/
structure Bounds (G : Gas) (Ω : Set State) (J : ℝ) : Prop where
  sound : ∀ y ∈ Ω, 0 < G.soundSpeed y ∧ G.soundSpeed y ≤ J
  strict : ∀ l ∈ Ω, ∀ r ∈ Ω, ShockSpeed.Strict G l r

theorem bounds_radius (m : GasSolver G b) :
    ∃ d ∈ Ioo 0 m.radius, Bounds G (closedBall b d) m.J := by
  obtain ⟨d,hd,strict⟩ := m.strictSpeeds
  refine ⟨d,hd,?_,fun x hx y hy => (strict x hx y hy).toStrict⟩
  intro y hy
  have inside := closedBall_subset_closedBall hd.2.le hy
  have pos := (m.estimates.regular y inside).soundSpeed_pos
  refine ⟨pos,(inv_le_inv₀ (zero_lt_one.trans_le m.one) pos).mp ?_⟩
  rw [← m.speed y inside]
  exact m.estimates.solver.lower _ inside

theorem nominal_fits (edge : Edge G b ε f.left f.wave f.right)
    (strict : ShockSpeed.Strict G f.left f.right) : f.Fits G (f.nominal G) := by
  obtain ⟨x,l,r,a,d⟩ := f
  change Edge G b ε l (a,d) r at edge
  change ShockSpeed.Strict G l r at strict
  cases edge with
  | shock drop strength sign jump =>
    have hu := sub_neg.mp (strength.trans_lt drop)
    have eq := ShockSpeed.actual_eq jump hu.ne
    rcases sign with ⟨rfl,hn,_⟩ | ⟨rfl,hp,_⟩
    · simpa [Front.Fits,Front.nominal,Front.interval,characteristic,drop,eq] using
        strict.z_shock jump hu hn
    · simpa [Front.Fits,Front.nominal,Front.interval,characteristic,drop,eq] using
        strict.w_shock jump hu hp
  | rare rise _ _ he law =>
    rcases law with ⟨rfl,hp,_⟩ | ⟨rfl,hp,_⟩
    · simpa [Front.Fits,Front.nominal,Front.interval,characteristic,rise.not_gt] using
        strict.z_rare he hp
    · simpa [Front.Fits,Front.nominal,Front.interval,characteristic,rise.not_gt] using
        strict.w_rare he hp
  | stationary => simp [Front.Fits,Front.nominal]

def Band (J : ℝ) (a : Family) (v : ℝ) : Prop :=
  match a with
  | slow => -J < v ∧ v < 0
  | contact => v = 0
  | fast => 0 < v ∧ v < J

theorem Front.Fits.band (h : f.Fits G v) (B : Bounds G Ω J)
    (hl : f.left ∈ Ω) (hr : f.right ∈ Ω) : Band J f.wave.1 v := by
  obtain ⟨pl,ul⟩ := B.sound _ hl
  obtain ⟨pr,ur⟩ := B.sound _ hr
  cases ha : f.wave.1 with
  | contact => simpa [Front.Fits,ha,Band] using h
  | slow | fast =>
    simp only [Front.Fits,ha,Front.interval,characteristic,reduceCtorEq,ite_false] at h
    split at h <;> obtain ⟨h₁,h₂⟩ := h <;> simp only [Band] <;> constructor <;> linarith

def rank : Family → ℕ
  | slow => 0
  | contact => 1
  | fast => 2

theorem Band.lt {a a' : Family} (h : Band J a v) (k : Band J a' w)
    (ha : rank a < rank a') : v < w := by
  cases a <;> cases a' <;> simp [rank] at ha
  all_goals simp only [Band] at h k
  all_goals linarith

/-- For consecutive rarefactions the shared characteristic separates
their speeds, including when the strengths happen to coincide. -/
theorem Front.Fits.next (h : f.Fits G v) (k : g.Fits G w)
    (link : f.right = g.left) (same : f.wave.1 = g.wave.1)
    (sound : f.wave.1 ≠ contact) (hf : 0 < f.wave.2) (hg : 0 < g.wave.2) :
    v < w := by
  simp only [Front.Fits,Front.interval,← same,sound,ite_false,hf.not_gt,hg.not_gt,link] at h k
  exact h.2.trans k.1

/-- A chain retaining both traces and the actual lift at each occurrence. -/
inductive Path (G : Gas) (b : State) (Ω : Set State) (ε : ℝ) : State → List Front → State → Prop
  | nil {l : State} (inside : l ∈ Ω) : Path G b Ω ε l [] l
  | cons {f : Front} {s : List Front} {r : State} (inside : f.left ∈ Ω)
      (edge : Edge G b ε f.left f.wave f.right) (tail : Path G b Ω ε f.right s r) :
      Path G b Ω ε f.left (f :: s) r

theorem Path.left (h : Path G b Ω ε l s r) : l ∈ Ω := by
  cases h <;> assumption

theorem Path.append (h : Path G b Ω ε l s u) (k : Path G b Ω ε u t r) :
    Path G b Ω ε l (s ++ t) r := by
  induction h with
  | nil => exact k
  | cons hl e _ ih => exact .cons hl e (ih k)

theorem Path.member (h : Path G b Ω ε l s r) (hf : f ∈ s) :
    f.left ∈ Ω ∧ f.right ∈ Ω ∧ Edge G b ε f.left f.wave f.right := by
  induction h with
  | nil => simp at hf
  | cons hl e tail ih =>
    rcases List.mem_cons.mp hf with rfl | hm
    · exact ⟨hl,tail.left,e⟩
    · exact ih hm

theorem Path.project (h : Path G b Ω ε l s r) :
    Chain G b Ω ε l (s.map Front.wave) r := by
  induction h with
  | nil hx => exact .nil hx
  | cons hl e _ ih => exact .cons hl e ih

theorem of_chain {a : List (Family × ℝ)} (h : Chain G b Ω ε l a r) (x : ℝ) :
    ∃ s : List Front, Path G b Ω ε l s r ∧ s.map Front.wave = a ∧ ∀ f ∈ s, f.x = x := by
  induction h with
  | nil hx => exact ⟨[],.nil hx,rfl,by simp⟩
  | @cons l u r v _ hl e _ ih =>
    obtain ⟨s,path,eq,atx⟩ := ih
    refine ⟨⟨x,l,u,v⟩ :: s,.cons (f := ⟨x,l,u,v⟩) hl e path,by simp [eq],?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hm
    · rfl
    · exact atx f hm

theorem Path.fits (h : Path G b Ω ε l s r) (B : Bounds G Ω J) (hf : f ∈ s) :
    f.Fits G (f.nominal G) := by
  obtain ⟨hl,hr,e⟩ := h.member hf
  exact nominal_fits e (B.strict _ hl _ hr)

theorem Path.band (h : Path G b Ω ε l s r) (B : Bounds G Ω J) (hf : f ∈ s) :
    Band J f.wave.1 (f.nominal G) :=
  (h.fits B hf).band B (h.member hf).1 (h.member hf).2.1

/-- The ordering of the *strengths* emitted by a Riemann problem.
Two entries of the same family must both be positive sound pieces. -/
def Before (a b : Family × ℝ) : Prop :=
  rank a.1 < rank b.1 ∨ (a.1 = b.1 ∧ a.1 ≠ contact ∧ 0 < a.2 ∧ 0 < b.2)

private theorem split_order (he : 0 < ε) {a : Family} (ha : a ≠ contact) (d : ℝ) :
    ((InitialFans.split ε d).map (Prod.mk a)).Pairwise Before := by
  rw [List.pairwise_map]
  rcases lt_trichotomy d 0 with hn | rfl | hp
  · rw [split_shock ε hn]
    exact List.pairwise_singleton _ _
  · simp
  · obtain ⟨eq,_,pos,_⟩ := split_rare he hp
    rw [eq,List.pairwise_replicate]
    exact .inr (.inr ⟨rfl,ha,pos,pos⟩)

theorem ordered_before (he : 0 < ε) (α k β : ℝ) :
    (ordered ε α k β).Pairwise Before := by
  have contact_order : ((single k).map (Prod.mk contact)).Pairwise Before := by
    unfold single
    split <;> simp
  rw [ordered,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨split_order he (by intro h; cases h) α,contact_order,?_⟩,
    split_order he (by intro h; cases h) β,?_⟩
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact .inl (by simp [rank])
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha <;> exact .inl (by simp [rank])

theorem Path.head_eq (h : Path G b Ω ε l (f :: s) r) : l = f.left := by
  cases h
  rfl

theorem Path.speeds (h : Path G b Ω ε l s r) (B : Bounds G Ω J)
    (order : (s.map Front.wave).Pairwise Before) :
    s.Pairwise (fun f g => f.nominal G < g.nominal G) := by
  suffices (s.map (Front.nominal G)).IsChain (· < ·) from List.pairwise_map.mp this.pairwise
  induction h with
  | nil => simp
  | @cons f t r hl e tail ih =>
    have first := nominal_fits e (B.strict _ hl _ tail.left)
    obtain ⟨prior,rest⟩ := List.pairwise_cons.mp order
    have steps := ih rest
    cases t with
    | nil => simp
    | cons g t =>
      refine List.IsChain.cons_cons ?_ steps
      have hg : g ∈ g :: t := List.mem_cons_self
      rcases prior g.wave (List.mem_map_of_mem hg) with diff | ⟨eq,sound,xf,xg⟩
      · exact (first.band B hl tail.left).lt (tail.band B hg) diff
      · exact first.next (tail.fits B hg) tail.head_eq eq sound xf xg

/-- A whole birth packet, retaining shocks, contacts and empty families.
No speed hypotheses on the list are needed. -/
theorem fan {α k β : ℝ} (he : 0 < ε)
    (h : Chain G b Ω ε l (ordered ε α k β) r) (B : Bounds G Ω J) (x : ℝ) :
    ∃ s : List Front, Path G b Ω ε l s r ∧ s.map Front.wave = ordered ε α k β ∧
      (∀ f ∈ s, f.x = x) ∧ s.Pairwise (fun f g => f.nominal G < g.nominal G) := by
  obtain ⟨s,path,eq,hx⟩ := of_chain h x
  exact ⟨s,path,eq,hx,path.speeds B (by rw [eq]; exact ordered_before he _ _ _)⟩

/-- A spatial order on one half-open lifted period. Speed breaks ties
only at a common lift. -/
structure Layout (G : Gas) (s : List Front) (z : ℝ) : Prop where
  inside : ∀ f ∈ s, f.x ∈ Ico z (z+1)
  ordered : s.Pairwise fun f g => f.x < g.x ∨ (f.x = g.x ∧ f.nominal G < g.nominal G)

variable {U : Profile} {m : GasSolver G b} {n : ℕ} {d z : ℝ}

/-- The same occurrences realize the sampled cyclic state path, the
given packets at the original lifts and the signed period roster. -/
structure Initial (m : GasSolver G b) (p : Sampling.Plan m.F U) (n : ℕ)
    (ε d : ℝ) (s : List Front) : Prop where
  bounds : Bounds G (closedBall b d) m.J
  path : Path G b (closedBall b d) ε (U ((p.grid n).grid.cut 0)) s (U ((p.grid n).grid.cut 0))
  layout : Layout G s ((p.grid n).grid.cut 0)
  waves : s.map Front.wave = p.periodFronts n ε
  nodes : ∃ packet : ℕ → List Front, s = (List.range (p.grid n).grid.n).flatMap packet ∧
    ∀ i ∈ (p.grid n).grid.I,
      Path G b (closedBall b d) ε (U ((p.grid n).grid.cut i)) (packet i)
        (U ((p.grid n).grid.cut (i+1))) ∧
      (packet i).map Front.wave = p.nodeFronts n ε ((p.grid n).node i) ∧
      (∀ f ∈ packet i, f.x = (p.grid n).lift i) ∧
      (packet i).Pairwise (fun f g => f.nominal G < g.nominal G)

/-- The input ball is chosen once, before the profile, mesh index or
fan tolerance. The larger ball also covers all intermediate traces. -/
theorem initial_radius (m : GasSolver G b) :
    ∃ d ∈ Ioo 0 m.radius, ∃ ρ ∈ Ioc 0 d, ∀ {U : Profile},
      (∀ x, U x ∈ closedBall b ρ) → ∀ (p : Sampling.Plan m.F U) (n : ℕ)
      (ε : ℝ), 0 < ε → ∃ s, Initial m p n ε d s := by
  obtain ⟨d,hd,B⟩ := bounds_radius m
  obtain ⟨a,ha,solve⟩ := chain_radius m (closedBall_mem_nhds _ hd.1)
  refine ⟨d,hd,min a d,⟨lt_min ha hd.1,min_le_right _ _⟩,?_⟩
  intro U inside p n ε he
  let q := p.grid n
  let cut := fun i => U (q.grid.cut i)
  let waves := fun i => p.nodeFronts n ε (q.node i)
  have small (i) : cut i ∈ closedBall b a :=
    closedBall_subset_closedBall (min_le_left _ _) (inside _)
  have node (i : ℕ) (hi : i ∈ q.grid.I) :
      ∃ s : List Front, Path G b (closedBall b d) ε (cut i) s (cut (i+1)) ∧
        s.map Front.wave = waves i ∧ (∀ f ∈ s, f.x = q.lift i) ∧
        s.Pairwise (fun f g => f.nominal G < g.nominal G) := by
    obtain ⟨hz,hk,hw⟩ := p.node_atoms n hi
    unfold waves q
    simp only [Sampling.Plan.nodeFronts,Sampling.Plan.pieces,hz,hk,hw]
    exact fan he (solve _ (small i) _ (small (i+1)) ε he) B _
  choose! packet step using node
  let row := fun k => (List.range k).flatMap packet
  have build (k : ℕ) (hk : k ≤ q.grid.n) :
      Path G b (closedBall b d) ε (cut 0) (row k) (cut k) ∧
      (row k).map Front.wave = (List.range k).flatMap waves ∧
      (∀ f ∈ row k, f.x ∈ Ico (q.grid.cut 0) (q.grid.cut k)) ∧
      (row k).Pairwise (fun f g => f.x < g.x ∨ (f.x = g.x ∧ f.nominal G < g.nominal G)) := by
    induction k with
    | zero =>
      exact ⟨.nil (closedBall_subset_closedBall (min_le_right _ _) (inside _)),
        rfl,by simp [row],by simp [row]⟩
    | succ k ih =>
      obtain ⟨path,proj,span,ord⟩ := ih (Nat.le_of_succ_le hk)
      have hi : k ∈ q.grid.I := q.grid.mem_I.mpr hk
      obtain ⟨last,eq,x,inc⟩ := step k hi
      obtain ⟨lo,up⟩ := q.inside k hi
      have join : row (k+1) = row k ++ packet k := by
        unfold row; rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
      rw [join,List.map_append,proj,eq,List.range_succ,List.flatMap_append,
        List.flatMap_singleton,List.pairwise_append]
      refine ⟨path.append last,rfl,?_,ord,?_,?_⟩
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact ⟨(span f hf).1,(span f hf).2.trans (lo.trans up)⟩
        · rw [x f hf]
          exact ⟨(q.grid.lift_subset hi (mem_Ico_of_Ioo (q.inside _ hi))).1,up⟩
      · exact inc.imp_of_mem fun {f g} hf hg lt => .inr ⟨(x _ hf).trans (x _ hg).symm,lt⟩
      · exact fun f hf g hg => .inl ((span f hf).2.trans (lo.trans_eq (x g hg).symm))
  obtain ⟨path,proj,span,ord⟩ := build _ le_rfl
  rw [show cut q.grid.n = cut 0 from p.seam n] at path
  rw [q.grid.period] at span
  exact ⟨_,B,path,⟨span,ord⟩,proj,packet,rfl,step⟩

/-- Natural labels leave room for later replacements. The fallback
value is never read on the active label set. -/
def entry (s : List Front) (i : ℕ) : Front :=
  s[i]?.getD ⟨0,0,0,contact,0⟩

def scene (G : Gas) (s : List Front) : Scene ℕ where
  labels := Finset.range s.length
  x i := (entry s i).x
  speed i := (entry s i).nominal G
  σ i := (entry s i).wave.2

variable {i j : ℕ} {p : Sampling.Plan m.F U} {c δ : ℝ}

/-- Equality of label sets. The scene enumerates by spatial order,
while the original roster groups its indices by family. -/
theorem Initial.labels (h : Initial m p n ε d s) :
    (scene G s).labels = Finiteness.Roster.ids (p.initialRoster n ε) := by
  have len : s.length = (p.periodFronts n ε).length := by rw [← h.waves,List.length_map]
  rw [scene,len,p.period_card,p.initial_ids,Finset.card_range]

theorem entry_eq (hi : i < s.length) : entry s i = s[i] := by
  simp [entry,List.getElem?_eq_getElem hi]

theorem entry_mem (hi : i ∈ (scene G s).labels) : entry s i ∈ s := by
  rw [entry_eq (Finset.mem_range.mp hi)]
  exact List.getElem_mem _

theorem Layout.order (L : Layout G s z) (hi : i ∈ (scene G s).labels)
    (hj : j ∈ (scene G s).labels) (lt : i < j) :
    (scene G s).x i < (scene G s).x j ∨
      ((scene G s).x i = (scene G s).x j ∧ (scene G s).speed i < (scene G s).speed j) := by
  have a := Finset.mem_range.mp hi
  have b := Finset.mem_range.mp hj
  simp only [scene,entry_eq a,entry_eq b]
  exact List.pairwise_iff_getElem.mp L.ordered i j a b lt

/-- The seam creates no additional coincident launches. -/
theorem Layout.same_lift (L : Layout G s z) (hi : i ∈ (scene G s).labels)
    (hj : j ∈ (scene G s).labels) (e : (scene G s).site i 0 = (scene G s).site j 0) :
    (scene G s).x i = (scene G s).x j := by
  have a : (scene G s).x i ∈ Ico z (z+1) := L.inside _ (entry_mem hi)
  have b : (scene G s).x j ∈ Ico z (z+1) := L.inside _ (entry_mem hj)
  rw [Scene.site_zero,Scene.site_zero] at e
  obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp e
  have lo : (-1 : ℤ) < k := by
    have : (-1 : ℝ) < k := by linarith only [hk,a.1,b.2]
    exact_mod_cast this
  have up : k < (1 : ℤ) := by
    have : (k : ℝ) < 1 := by linarith only [hk,a.2,b.1]
    exact_mod_cast this
  rw [show k = 0 by omega,Int.cast_zero] at hk
  exact sub_eq_zero.mp hk

theorem Layout.same_order (L : Layout G s z) (hi : i ∈ (scene G s).labels)
    (hj : j ∈ (scene G s).labels) (lt : i < j)
    (e : (scene G s).site i 0 = (scene G s).site j 0) :
    (scene G s).speed i < (scene G s).speed j :=
  ((L.order hi hj lt).resolve_left (L.same_lift hi hj e).not_lt).2

theorem Layout.separated (L : Layout G s z) : (scene G s).Separated := by
  intro i hi j hj ne eq e
  rcases ne.lt_or_gt with lt | lt
  · exact (L.same_order hi hj lt e).ne eq
  · exact (L.same_order hj hi lt e.symm).ne eq.symm

/-- The initial separation hypothesis of `Tracker.Prefix.rigid_separated`,
valid even for an arbitrary choice of the second fixed speed. -/
theorem Layout.rigid_separated (L : Layout G s z) (c : ℝ) :
    ((scene G s).restrict ((scene G s).rigid c)).Separated :=
  fun i hi j hj => L.separated i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1

theorem Band.zero_iff {a : Family} (h : Band J a v) : v = 0 ↔ a = contact := by
  cases a with
  | slow => exact iff_of_false h.2.ne (by intro e; cases e)
  | contact => exact iff_of_true h rfl
  | fast => exact iff_of_false h.1.ne' (by intro e; cases e)

theorem Band.upper {a : Family} (h : Band J a v) (hJ : 0 < J) : v < J := by
  cases a with
  | slow => exact h.2.trans hJ
  | contact => exact (show v = 0 from h).trans_lt hJ
  | fast => exact h.2

theorem Band.sign {a : Family} (h : Band J a v) (k : Band J a w) :
    (0 < v → 0 < w) ∧ (v < 0 → w < 0) := by
  cases a <;> simp only [Band] at h k <;> constructor <;> intro <;> linarith

/-- The signed speed bands separate the three families everywhere
in the period, including comparisons between distinct nodes. -/
theorem Initial.family_order (h : Initial m p n ε d s)
    (hi : i ∈ (scene G s).labels) (hj : j ∈ (scene G s).labels)
    (lt : rank (entry s i).wave.1 < rank (entry s j).wave.1) :
    (scene G s).speed i < (scene G s).speed j :=
  (h.path.band h.bounds (entry_mem hi)).lt (h.path.band h.bounds (entry_mem hj)) lt

/-- For a nonphysical speed at least the chart bound, precisely the
stationary contacts are rigid at birth. -/
theorem Initial.rigid (h : Initial m p n ε d s) (hc : m.J ≤ c)
    (hi : i ∈ (scene G s).labels) :
    i ∈ (scene G s).rigid c ↔ (entry s i).wave.1 = contact := by
  have band := h.path.band h.bounds (entry_mem hi)
  rw [Scene.rigid,Finset.mem_filter,and_iff_right hi]
  exact (or_iff_left ((band.upper (zero_lt_one.trans_le m.one)).trans_le hc).ne).trans
    band.zero_iff

/-- Besides the adjustment required by the tracker, keep the strict
characteristic inequalities for each moving edge. -/
structure Launch (G : Gas) (s : List Front) (J c δ : ℝ) (v : ℕ → ℝ) : Prop where
  adjustment : (scene G s).Adjustment ((scene G s).rigid c) δ v
  fits : ∀ i ∈ (scene G s).labels, (entry s i).Fits G (v i)
  band : ∀ i ∈ (scene G s).labels, Band J (entry s i).wave.1 (v i)

/-- Simultaneously preserve the tolerance, all nominal strict comparisons,
the open intervals at the acoustic fronts and any further open constraints.
No genericity is required of the nominal speeds. -/
theorem Layout.perturb_in (L : Layout G s z) (h : Path G b Ω ε l s r)
    (B : Bounds G Ω J) (c : ℝ) (hδ : 0 < δ) {P : (ℕ → ℝ) → Prop}
    (near : ∀ᶠ v in 𝓝 (scene G s).speed, P v) :
    ∃ v, P v ∧ Launch G s J c δ v := by
  let F := scene G s
  have base : (F.restrict (F.rigid c)).Regular :=
    Scene.regular_of_two_speeds (a := 0) (b := c) (L.rigid_separated c)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
  have small : ∀ᶠ v in 𝓝 F.speed, ∀ i ∈ F.labels, |v i - F.speed i| < δ := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    have cont : Continuous (fun v : ℕ → ℝ => |v i - F.speed i|) := by fun_prop
    exact cont.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  have order : ∀ᶠ v in 𝓝 F.speed, ∀ i ∈ F.labels, ∀ j ∈ F.labels,
      F.speed i < F.speed j → v i < v j := by
    refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ => ?_
    by_cases lt : F.speed i < F.speed j
    · filter_upwards [(continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt lt] with v hv using fun _ => hv
    · exact Eventually.of_forall fun _ e => (lt e).elim
  have moving : ∀ᶠ v in 𝓝 F.speed, ∀ i ∈ F.labels, (entry s i).wave.1 ≠ contact →
      v i ∈ (entry s i).interval G := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    by_cases hc : (entry s i).wave.1 = contact
    · exact Eventually.of_forall fun _ ne => (ne hc).elim
    have mem : F.speed i ∈ (entry s i).interval G := by
      simpa only [Front.Fits,hc,ite_false] using! h.fits B (entry_mem hi)
    have op : IsOpen ((entry s i).interval G) := by
      simp only [Front.interval]
      split <;> exact isOpen_Ioo
    filter_upwards [(continuous_apply i).continuousAt.preimage_mem_nhds (op.mem_nhds mem)]
      with v hv using fun _ => hv
  obtain ⟨v,⟨hp,hs,ho,hm⟩,fix,reg⟩ := Scene.perturb_in (F := F)
    (Finset.filter_subset _ _) base (near.and (small.and (order.and moving)))
  have fits (i) (hi : i ∈ F.labels) : (entry s i).Fits G (v i) := by
    unfold Front.Fits
    split
    · rename_i hc
      have eq : F.speed i = 0 := (h.band B (entry_mem hi)).zero_iff.mpr hc
      exact (fix i (Finset.mem_filter.mpr ⟨hi,.inl eq⟩)).trans eq
    · exact hm i hi ‹_›
  have band (i) (hi : i ∈ F.labels) : Band J (entry s i).wave.1 (v i) :=
    (fits i hi).band B (h.member (entry_mem hi)).1 (h.member (entry_mem hi)).2.1
  exact ⟨v,hp,⟨fix,hs,ho,fun i hi => (h.band B (entry_mem hi)).sign (band i hi),reg⟩,fits,band⟩

theorem Initial.perturb (h : Initial m p n ε d s) (c : ℝ) (hδ : 0 < δ) :
    ∃ v, Launch G s m.J c δ v := by
  obtain ⟨v,_,a⟩ := h.layout.perturb_in h.path h.bounds c hδ
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨v,a⟩

variable {V : ℕ → ℝ}

theorem Launch.family_order (a : Launch G s J c δ V)
    (hi : i ∈ (scene G s).labels) (hj : j ∈ (scene G s).labels)
    (lt : rank (entry s i).wave.1 < rank (entry s j).wave.1) : V i < V j :=
  (a.band i hi).lt (a.band j hj) lt

theorem Launch.below (a : Launch G s J c δ V) (hJ : 0 < J) (hc : J ≤ c)
    (hi : i ∈ (scene G s).labels) : V i < c :=
  ((a.band i hi).upper hJ).trans_le hc

theorem Launch.stationary (a : Launch G s J c δ V)
    (hi : i ∈ (scene G s).labels) : V i = 0 ↔ (entry s i).wave.1 = contact :=
  (a.band i hi).zero_iff

theorem Launch.same_order (a : Launch G s J c δ V) (L : Layout G s z)
    (hi : i ∈ (scene G s).labels) (hj : j ∈ (scene G s).labels) (lt : i < j)
    (e : (scene G s).site i 0 = (scene G s).site j 0) : V i < V j :=
  a.adjustment.order i hi j hj (L.same_order hi hj lt e)

/-- The tracker can choose this launch at time zero for any data and
transition rule whose initial nominal scene is the constructed scene. -/
theorem Initial.tuned {α : Type*} (h : Initial m p n ε d s) (A : Tracker ℕ α)
    (start : A.launch A.data A.initial = scene G s) (pos : 0 < A.ε) :
    ∃ v, A.Tuned A.data A.initial v ∧ Launch G s m.J A.c A.ε v := by
  obtain ⟨v,hv⟩ := h.perturb A.c pos
  refine ⟨v,?_,hv⟩
  rw [Tracker.Tuned,start]
  exact hv.adjustment

/-- Up to and including the next arrival the ordered lifts stay in
one period. At a common lift, strict order comes from the launch itself. -/
theorem Launch.order_to_end (a : Launch G s J c δ V) (L : Layout G s z)
    (hi : i ∈ (scene G s).labels) (hj : j ∈ (scene G s).labels) (lt : i < j)
    {t : ℝ} (ht : 0 < t) (free : ∀ u ∈ Ioo 0 t, ¬ (((scene G s).withSpeeds V).arrivals u).Nonempty) :
    let F := (scene G s).withSpeeds V
    (F.track i).x t ≤ (F.track j).x t ∧ (F.track j).x t ≤ (F.track i).x t + 1 := by
  intro F
  have lo : F.x i ∈ Ico z (z+1) := L.inside _ (entry_mem hi)
  have up : F.x j ∈ Ico z (z+1) := L.inside _ (entry_mem hj)
  have wrap : (F.track j).x 0 + (0 : ℤ) < (F.track i).x 0 + (1 : ℤ) := by
    simp only [Scene.track,mul_zero,add_zero,Int.cast_zero,Int.cast_one]
    exact up.2.trans_le (add_le_add_left lo.1 _)
  refine ⟨?_,by simpa using Scene.order_to_end (F := F) free hj hi ht wrap⟩
  rcases L.order hi hj lt with h | ⟨e,h⟩
  · have before : (F.track i).x 0 + (0 : ℤ) < (F.track j).x 0 + (0 : ℤ) := by
      simpa [Scene.track,F,Scene.withSpeeds] using h
    simpa using Scene.order_to_end (F := F) free hi hj ht before
  · have hv := a.adjustment.order i hi j hj h
    change (scene G s).x i + V i * t ≤ (scene G s).x j + V j * t
    rw [e]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hv.le ht.le) _

theorem Launch.open_flight (a : Launch G s J c δ V) (L : Layout G s z)
    (hi : i ∈ (scene G s).labels) (hj : j ∈ (scene G s).labels) (lt : i < j)
    {t : ℝ} (ht : 0 < t) (free : ((scene G s).withSpeeds V).Clear t) :
    let F := (scene G s).withSpeeds V
    (F.track i).x t < (F.track j).x t ∧ (F.track j).x t < (F.track i).x t + 1 := by
  intro F
  obtain ⟨left,right⟩ := a.order_to_end L hi hj lt ht
    (fun u hu => free u ⟨hu.1,hu.2.le⟩)
  have ne : F.site i t ≠ F.site j t := fun eq =>
    lt.ne (a.adjustment.regular.separated.injective (free t ⟨ht,le_rfl⟩) hi hj eq)
  refine ⟨left.lt_of_ne (fun eq => ne (congrArg Int.fract eq)),right.lt_of_ne ?_⟩
  intro eq
  exact ne (Scene.same_site.mpr ⟨-1,by unfold Crossings.gap; rw [eq]; push_cast; ring⟩)

/-- Successor in the cyclic list, including the last-to-first pair. -/
def Next (s : List Front) (i j : ℕ) : Prop :=
  j = i+1 ∨ (i+1 = s.length ∧ j = 0)

private theorem Path.nil_eq (h : Path G b Ω ε l [] r) : l = r := by cases h; rfl

private theorem Path.traces (h : Path G b Ω ε l s r) (hi : i < s.length) :
    (i = 0 → (entry s i).left = l) ∧ (i+1 = s.length → (entry s i).right = r) ∧
      (i+1 < s.length → (entry s i).right = (entry s (i+1)).left) := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons f t r _ _ tail ih =>
    cases i with
    | zero =>
      refine ⟨fun _ => rfl,?_,?_⟩
      · cases t with
        | nil => exact fun _ => tail.nil_eq
        | cons => simp
      · cases t with
        | nil => simp
        | cons => exact fun _ => tail.head_eq
    | succ i =>
      rw [List.length_cons] at hi ⊢
      have h := ih (Nat.lt_of_succ_lt_succ hi)
      exact ⟨by simp,fun he => h.2.1 (Nat.succ.inj he),
        fun ht => h.2.2 (Nat.lt_of_succ_lt_succ ht)⟩

theorem Path.link (h : Path G b Ω ε l s l) (hi : i < s.length) (hj : j < s.length)
    (next : Next s i j) : (entry s i).right = (entry s j).left := by
  rcases next with rfl | ⟨last,first⟩
  · exact (h.traces hi).2.2 hj
  · exact ((h.traces hi).2.1 last).trans ((h.traces hj).1 first).symm

/-- In the open period the arriving lifts must coincide. Across the
seam the last lift must catch the next translate of the first one.
In either case an intervening label would make a triple meeting. -/
theorem Launch.first_next (a : Launch G s J c δ V) (L : Layout G s z)
    {t : ℝ} (first : ((scene G s).withSpeeds V).First t)
    (pair : (i,j) ∈ ((scene G s).withSpeeds V).arrivals t) : Next s i j := by
  let F := (scene G s).withSpeeds V
  let X := fun k => (F.track k).x t
  obtain ⟨hi,hj,hv,site⟩ := Scene.mem_arrivals.mp pair
  change i ∈ (scene G s).labels at hi
  change j ∈ (scene G s).labels at hj
  have ni : i < s.length := Finset.mem_range.mp hi
  have nj : j < s.length := Finset.mem_range.mp hj
  have ord {u v : ℕ} (hu : u < s.length) (hw : v < s.length) (lt : u < v) :
      X u ≤ X v ∧ X v ≤ X u + 1 :=
    a.order_to_end L (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hw)
      lt first.pos first.before
  have only {k : ℕ} (hk : k < s.length) (e : F.site k t = F.site i t) : k = i ∨ k = j := by
    have inc := (a.adjustment.regular.binary.pending first.pos).incoming _ pair
    exact inc.only k (Finset.mem_range.mpr hk) (by simpa only [Scene.move_site_zero] using e)
  obtain ⟨m,hm⟩ := Scene.same_site.mp site
  change X j - X i = m at hm
  have gain : X j - X i < F.x j - F.x i := by
    change F.speed j < F.speed i at hv
    simp only [X,Scene.track]
    linarith only [mul_lt_mul_of_pos_right hv first.pos]
  rcases lt_trichotomy i j with lt | rfl | lt
  · have lo : (0 : ℤ) ≤ m := by
      exact_mod_cast (sub_nonneg.mpr (ord ni nj lt).1).trans_eq hm
    have up : m < (1 : ℤ) := by
      have left : F.x i ∈ Ico z (z+1) := L.inside _ (entry_mem hi)
      have right : F.x j ∈ Ico z (z+1) := L.inside _ (entry_mem hj)
      have : (m : ℝ) < 1 := by linarith only [left.1,right.2,gain,hm]
      exact_mod_cast this
    rw [show m = 0 by omega,Int.cast_zero] at hm
    left
    by_contra ne
    have between : i+1 < j := by omega
    have nk := between.trans nj
    have eq : X (i+1) = X i := le_antisymm
      ((ord nk nj between).1.trans_eq (sub_eq_zero.mp hm)) (ord ni nk (Nat.lt_succ_self _)).1
    have := only nk (congrArg Int.fract eq)
    omega
  · exact (lt_irrefl _ hv).elim
  · have lo : (-1 : ℤ) ≤ m := by
      have : (-1 : ℝ) ≤ m := by linarith only [hm,(ord nj ni lt).2]
      exact_mod_cast this
    have up : m < (0 : ℤ) := by
      have hx : F.x j ≤ F.x i := (L.order hj hi lt).elim (·.le) (·.1.le)
      have : (m : ℝ) < 0 := by linarith only [hm,hx,gain]
      exact_mod_cast this
    rw [show m = -1 by omega,Int.cast_neg,Int.cast_one] at hm
    right
    constructor
    · by_contra ne
      have nk : i+1 < s.length := by omega
      have eq : X (i+1) = X i := by
        linarith only [hm,(ord ni nk (Nat.lt_succ_self _)).1,(ord nj nk (by omega)).2]
      have := only nk (congrArg Int.fract eq)
      omega
    · by_contra ne
      have nk : 0 < s.length := by omega
      have eq : X 0 = X j := by
        linarith only [hm,(ord nk nj (by omega)).1,(ord nk ni (by omega)).2]
      have := only nk ((congrArg Int.fract eq).trans site)
      omega

theorem strength_ne {a : Family × ℝ} (h : Edge G b ε l a r) : a.2 ≠ 0 := by
  cases h with
  | shock hn => exact hn.ne
  | rare hp => exact hp.ne'
  | stationary hn => exact hn

theorem rank_injective : Function.Injective rank := by
  intro a b eq
  cases a <;> cases b <;> simp_all [rank]

/-- The incoming pair shares its middle state in left-to-right order.
Two sounds of one family require at least one shock. This also applies
when the faster front is the last entry of the period. -/
theorem Launch.incoming (a : Launch G s J c δ V) (L : Layout G s z)
    (h : Path G b Ω ε l s l) {t : ℝ} (first : ((scene G s).withSpeeds V).First t)
    (pair : (i,j) ∈ ((scene G s).withSpeeds V).arrivals t) :
    let f := entry s i
    let g := entry s j
    Next s i j ∧ f.right = g.left ∧
      (rank g.wave.1 < rank f.wave.1 ∨
        (f.wave.1 = g.wave.1 ∧ f.wave.1 ≠ contact ∧ (f.wave.2 < 0 ∨ g.wave.2 < 0))) := by
  intro f g
  obtain ⟨hi,hj,hv,_⟩ := Scene.mem_arrivals.mp pair
  change i ∈ (scene G s).labels at hi
  change j ∈ (scene G s).labels at hj
  change V j < V i at hv
  have next := a.first_next L first pair
  have link := h.link (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) next
  refine ⟨next,link,?_⟩
  rcases lt_trichotomy (rank g.wave.1) (rank f.wave.1) with lt | eq | lt
  · exact .inl lt
  · have same := rank_injective eq.symm
    have sound : f.wave.1 ≠ contact := by
      intro hc
      have ei := (a.stationary hi).mpr hc
      have ej := (a.stationary hj).mpr (same.symm.trans hc)
      exact hv.ne (ej.trans ei.symm)
    refine .inr ⟨same,sound,?_⟩
    by_contra! hn
    have xf := hn.1.lt_of_ne (strength_ne (h.member (entry_mem hi)).2.2).symm
    have xg := hn.2.lt_of_ne (strength_ne (h.member (entry_mem hj)).2.2).symm
    exact hv.asymm ((a.fits i hi).next (a.fits j hj) link same sound xf xg)
  · exact (hv.asymm (a.family_order hi hj lt)).elim

/-- The nominal speed on a compressive sound front satisfies all
three jump equations before adjustment. -/
theorem shock_nominal (e : Edge G b ε f.left f.wave f.right) (ha : f.wave.1 ≠ contact)
    (hn : f.wave.2 < 0) :
    EntropyProduction.RankineHugoniot G f.left f.right (f.nominal G) := by
  rw [Front.nominal,ite_eq_right ha,ite_eq_left hn]
  obtain ⟨x,l,r,a,d⟩ := f
  change Edge G b ε l (a,d) r at e
  cases e with
  | shock drop strength _ jump =>
    rw [ShockSpeed.actual_eq jump (sub_neg.mp (strength.trans_lt drop)).ne]
    exact jump
  | rare rise => exact (hn.not_gt rise).elim
  | stationary => exact (ha rfl).elim

/-- The first flight for the tracker. No transition hypothesis enters
until a pending pair actually has to be replaced. -/
theorem Initial.first_flight {α : Type*} (h : Initial m p n ε d s) (A : Tracker ℕ α)
    (start : A.launch A.data A.initial = scene G s) (pos : 0 < A.ε) {T : ℝ} (hT : 0 < T) :
    ∃ v, A.Tuned A.data A.initial v ∧ Launch G s m.J A.c A.ε v ∧
      let F := (scene G s).withSpeeds v
      (F.Clear T ∧ A.Finished T 0 A.data (F.move T)) ∨
        ∃ t ≤ T, F.First t ∧ A.Prefix T 0 t A.data (F.move t) (F.arrivals t) := by
  obtain ⟨v,tuned,a⟩ := h.tuned A start pos
  refine ⟨v,tuned,a,?_⟩
  let F := (scene G s).withSpeeds v
  have changeSpeed : A.initial.withSpeeds v = F := by
    have eq := congrArg (fun H : Scene ℕ => H.withSpeeds v) start
    exact eq
  have init : A.Prefix T 0 0 A.data A.initial ∅ := .start
  rcases F.next_flight hT.le with ⟨t,le,first⟩ | clear
  · right
    refine ⟨t,le,first,?_⟩
    change A.Prefix T 0 t A.data (F.move t) (F.arrivals t)
    rw [← changeSpeed] at first ⊢
    simpa only [zero_add] using init.fly tuned first (by simpa only [zero_add] using le)
  · left
    refine ⟨clear,0,A.initial,init,?_⟩
    right
    refine ⟨hT,v,tuned,?_,?_⟩
    · rw [sub_zero,changeSpeed]; exact clear
    · rw [sub_zero,changeSpeed]

/-- Forget the traces and retain the lifted fronts of one family. -/
def stage (s : List Front) (a : Family) : List Crossings.Front :=
  s.filterMap fun f => if f.wave.1 = a then some ⟨f.x,f.wave.2⟩ else none

private theorem stage_packet (a : Family) {x : ℝ} (hx : ∀ f ∈ s, f.x = x) :
    stage s a = (s.map Front.wave).filterMap fun w =>
      if w.1 = a then some ⟨x,w.2⟩ else none := by
  induction s with
  | nil => rfl
  | cons f s ih =>
    have eq := ih (fun g hg => hx g (List.mem_cons_of_mem _ hg))
    simp only [stage,List.filterMap_cons,List.map_cons,hx f List.mem_cons_self] at eq ⊢
    rw [eq]

/-- The per-family lists agree in order, location and strength with
the initial diagram, even when a family has no entries at some cuts. -/
theorem Initial.stage (h : Initial m p n ε d s) (a : Family) :
    stage s a = p.initialStage n ε a := by
  obtain ⟨packet,rfl,at_node⟩ := h.nodes
  rw [LaunchSpeeds.stage,List.filterMap_flatMap,Sampling.Plan.initialStage,InitialFans.launch]
  refine List.flatMap_congr fun i hi => ?_
  obtain ⟨_,proj,hx,_⟩ := at_node i ((p.grid n).grid.mem_I.mpr (List.mem_range.mp hi))
  change LaunchSpeeds.stage (packet i) a = _
  rw [stage_packet a hx,proj]
  cases a <;> simp [Sampling.Plan.nodeFronts,List.filterMap_map,Crossings.packet]

/-! The first pending group is left to the transition rule. To iterate,
the rule must replace one pair at a time, preserve the cyclic traces
and order of the other labels, and assign new speeds after all pending
pairs have been resolved. The mixed case needs a representation of
nonphysical fronts in addition to the three physical families here. -/

end LaunchSpeeds
end PeriodicEuler
end
end
