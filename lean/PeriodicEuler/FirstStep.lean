-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BinaryChoice

@[expose] public section
noncomputable section
open Metric Set
namespace PeriodicEuler
namespace FirstStep

open PrefixLink.CrossingGeometry Family InitialFans LaunchSpeeds FreeFlight
open UnitInteractions (Event front mass mass_front mass_add)
open scoped Classical
set_option autoImplicit false

variable {G : Gas} {b l r A B : State} {m : GasSolver G b} {Ω : Set State}
  {ε η θ α β k x c : ℝ}

/-- Only a family without incoming mass uses the birth mesh. -/
def pieces (ε p σ : ℝ) : List ℝ :=
  if p = 0 then InitialFans.split ε σ else single σ

def limit (ε p σ : ℝ) : ℝ :=
  if p = 0 then ε else max ε σ

theorem limit_ge (ε p σ : ℝ) : ε ≤ limit ε p σ := by
  unfold limit
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem pieces_coe (ε p σ : ℝ) : (pieces ε p σ : Multiset ℝ) = outgoing ε p σ := by
  unfold pieces outgoing
  split <;> simp

theorem pieces_sum (he : 0 < ε) (p σ : ℝ) : (pieces ε p σ).sum = σ := by
  unfold pieces
  split
  · exact split_sum he _
  · exact single_sum _

/-- Use the equal-piece induction of InitialFans with a separate mesh on
each leg. On a continuing positive leg the ceiling is exactly one. -/
theorem pieces_eq (he : 0 < ε) (p σ : ℝ) :
    pieces ε p σ = InitialFans.split (limit ε p σ) σ := by
  by_cases hp : p = 0
  · simp only [pieces,limit,hp,ite_true]
  rw [pieces,ite_eq_right hp,limit,ite_eq_right hp]
  by_cases hs : 0 < σ
  · have hm := he.trans_le (le_max_left ε σ)
    have hn : ⌈σ / max ε σ⌉₊ = 1 := by
      have lo := Nat.ceil_pos.mpr (div_pos hs hm)
      have hi : ⌈σ / max ε σ⌉₊ ≤ 1 :=
        Nat.ceil_le.mpr (by simpa using (div_le_one hm).mpr (le_max_right ε σ))
      omega
    simp [InitialFans.split,single,hs,hs.ne',hn]
  · rw [InitialFans.split,ite_eq_right hs]

theorem widen_edge {v : Family × ℝ} (h : Edge G b ε l v r) (le : ε ≤ η) :
    Edge G b η l v r := by
  cases h with
  | shock d s a j => exact .shock d s a j
  | rare d size s i law => exact .rare d (size.trans le) s i law
  | stationary nz v p s => exact .stationary nz v p s

theorem widen {vs : List (Family × ℝ)} (h : Chain G b Ω ε l vs r) (le : ε ≤ η) :
    Chain G b Ω η l vs r := by
  induction h with
  | nil hl => exact .nil hl
  | cons hl edge _ ih => exact .cons hl (widen_edge edge le) ih

/-- The output ball admits the single-wave chain construction. Its
larger neighbourhood also supplies strict speed bounds at every piece. -/
structure Box (m : GasSolver G b) where
  p : PhysicalEvents.Box m
  u : SimpleFront.Box p
  q : MeetingRule.Box p
  d : ℝ
  positive : 0 < d
  inside : d ≤ m.radius
  bounds : Bounds G (closedBall b d) m.J
  cut : ∀ l ∈ closedBall b p.radius, ∀ r ∈ closedBall b p.radius, ∀ η > 0,
    Chain G b (closedBall b d) η l (ordered η (m.F.α l r) (m.F.k l r) (m.F.β l r)) r

theorem exists_box (m : GasSolver G b) : Nonempty (Box m) := by
  obtain ⟨d,hd,bounds⟩ := bounds_radius m
  obtain ⟨s,hs,cut⟩ := chain_radius m (closedBall_mem_nhds _ hd.1)
  obtain ⟨p⟩ := PhysicalEvents.exists_joint m
  have sub := closedBall_subset_closedBall (x := b) (min_le_left p.radius s)
  let p' : PhysicalEvents.Box m := { p with
    radius := min p.radius s
    positive := lt_min p.positive hs
    size := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)).trans p.size
    fan := fun _ hl _ hr => p.fan _ (sub hl) _ (sub hr) }
  obtain ⟨u⟩ := SimpleFront.exists_box p'
  obtain ⟨q⟩ := MeetingRule.exists_box p'
  have small := closedBall_subset_closedBall (x := b) (min_le_right p.radius s)
  exact ⟨⟨p',u,q,d,hd.1,hd.2.le,bounds,fun _ hl _ hr => cut _ (small hl) _ (small hr)⟩⟩

variable {D : Box m}

/-- Prescribed slow, stationary and fast strengths, with independent
incoming masses. Recovery is used on each leg separately, so the outer
states need not solve the accurate Riemann problem. -/
theorem prescribed (D : Box m) (he : 0 < ε)
    (hl : l ∈ closedBall b D.p.radius) (hr : r ∈ closedBall b D.p.radius)
    (out : TwoSounds.Outgoing m (closedBall b D.p.radius) D.u.δ l A B r α k β)
    (z w : ℝ) :
    Chain G b (closedBall b D.d) (limit ε z α) l ((pieces ε z α).map (Prod.mk slow)) A ∧
    Chain G b (closedBall b D.d) ε A ((single k).map (Prod.mk contact)) B ∧
    Chain G b (closedBall b D.d) (limit ε w β) B ((pieces ε w β).map (Prod.mk fast)) r := by
  have recov := fun (x : State) (hx : x ∈ closedBall b D.p.radius)
      (y : State) (hy : y ∈ closedBall b D.p.radius) =>
    D.p.recovers x (D.p.toBox.subset hx) y (D.p.toBox.subset hy)
  obtain ⟨az,bz,kz,_⟩ := (recov _ hl _ out.left).z (σ := α)
    (show A = PhysicalTimes.zEnd m.curves (α,l) from out.z).symm
  obtain ⟨ac,bc,kc,_⟩ := (recov _ out.left _ out.right).contact out.velocity_eq out.pressure_eq
  obtain ⟨aw,bw,kw,_⟩ := (recov _ out.right _ hr).w (σ := β)
    (show B = PhysicalTimes.wStart m.curves (β,r) from out.w).symm
  refine ⟨?_,?_,?_⟩
  · rw [pieces_eq he]
    simpa [ordered,az,bz,kz,single] using
      D.cut _ hl _ out.left _ (he.trans_le (limit_ge ε z α))
  · simpa only [ordered,ac,bc,kc,out.entropy_eq,split_zero,List.map_nil,List.nil_append,
      List.append_nil] using D.cut _ out.left _ out.right ε he
  · rw [pieces_eq he]
    simpa [ordered,aw,bw,kw,single] using
      D.cut _ out.right _ hr _ (he.trans_le (limit_ge ε w β))

/-- All later meetings use the same boxes as the first pair. -/
abbrev Pair (D : Box m) (ε : ℝ) := BinaryChoice.Meeting D.u D.q ε

namespace Pair
variable (a : Pair D ε)

def inputMass (f : Family) := mass (MeetingRule.input a.first a.next f)

def strength (θ : ℝ) : Family → ℝ
  | slow => if a.fast then (a.choose θ).v else (a.choose θ).u
  | contact => (a.choose θ).l
  | fast => if a.fast then (a.choose θ).u else (a.choose θ).v

def packet (θ : ℝ) (f : Family) :=
  if f = contact then single (a.choose θ).l
  else pieces ε (a.inputMass f) (a.strength θ f)

def waves (θ : ℝ) : List (Family × ℝ) :=
  (a.packet θ slow).map (Prod.mk slow) ++ (a.packet θ contact).map (Prod.mk contact) ++
    (a.packet θ fast).map (Prod.mk fast)

def bound (θ : ℝ) :=
  max (limit ε (a.inputMass slow) (a.strength θ slow))
    (limit ε (a.inputMass fast) (a.strength θ fast))

theorem sum (he : 0 < ε) (θ : ℝ) (f : Family) :
    (a.packet θ f).sum = a.strength θ f := by
  by_cases hf : f = contact
  · subst f
    simp [packet,strength]
  · rw [packet,ite_eq_right hf,pieces_sum he]

theorem sound (he : 0 < ε) (θ : ℝ) {f : Family} (hf : f ≠ contact) :
    UnitInteractions.Output (a.inputMass f) (a.strength θ f) ↑(a.packet θ f) := by
  rw [packet,ite_eq_right hf,pieces_coe]
  exact (outgoing_spec he _ _).1

/-- The test looks at the two occurrences before any signed addition. -/
theorem absent (f : Family) :
    a.inputMass f = 0 ↔ a.first.1 ≠ f ∧ a.next.1 ≠ f := by
  have h₁ := abs_pos.mpr (strength_ne a.one)
  have h₂ := abs_pos.mpr (strength_ne a.two)
  by_cases hf : a.first.1 = f <;> by_cases hg : a.next.1 = f <;>
    simp [inputMass,MeetingRule.input,hf,hg,mass,h₁.ne',h₂.ne',
      (add_pos h₁ h₂).ne']

theorem birth (θ : ℝ) {f : Family} (hf : f ≠ contact) (hp : a.inputMass f = 0) :
    a.packet θ f = InitialFans.split ε (a.strength θ f) := by
  rw [packet,ite_eq_right hf,pieces,ite_eq_left hp]

theorem continuing (θ : ℝ) {f : Family} (hf : f ≠ contact) (hp : a.inputMass f ≠ 0) :
    a.packet θ f = single (a.strength θ f) := by
  rw [packet,ite_eq_right hf,pieces,ite_eq_right hp]

theorem split_rule (θ : ℝ) {f : Family} (hf : f ≠ contact) :
    a.packet θ f = if a.first.1 ≠ f ∧ a.next.1 ≠ f then
      InitialFans.split ε (a.strength θ f) else single (a.strength θ f) := by
  split
  · rename_i h
    exact a.birth θ hf ((a.absent f).mpr h)
  · rename_i h
    exact a.continuing θ hf (mt (a.absent f).mp h)

theorem primary (θ : ℝ) :
    a.packet θ (MeetingRule.primary a.first) = single (a.choose θ).u := by
  have h := a.initial.labels
  have live : a.inputMass (MeetingRule.primary a.first) ≠ 0 := by
    rw [inputMass,h.xy,mass_add,mass_front,mass_front]
    exact (add_pos_of_pos_of_nonneg (abs_pos.mpr h.live.first) (abs_nonneg _)).ne'
  rw [a.continuing θ (by unfold MeetingRule.primary; split <;> simp) live]
  unfold MeetingRule.primary
  change single (a.strength θ (if a.fast then fast else slow)) = _
  cases hx : a.fast <;> simp [strength,hx]

theorem secondary (θ : ℝ) :
    a.packet θ (MeetingRule.secondary a.first) = pieces ε |(a.choose θ).z| (a.choose θ).v := by
  have hz : a.inputMass (MeetingRule.secondary a.first) = |(a.choose θ).z| := by
    rw [inputMass,a.initial.labels.z,mass_front,BinaryChoice.Meeting.choose]
    split <;> rfl
  rw [packet,ite_eq_right (show MeetingRule.secondary a.first ≠ contact by
    unfold MeetingRule.secondary; split <;> simp),hz]
  change pieces _ _ (a.strength θ (if a.fast then slow else fast)) = _
  cases hx : a.fast <;> simp [strength,hx]

theorem stationary (θ : ℝ) : a.packet θ contact = single (a.choose θ).l :=
  ite_eq_left rfl

/-- On the accurate branch the ordered row realizes the family outputs
of MeetingRule, with the original split multiplicities. -/
theorem accurate_output (high : θ ≤ a.product) (f : Family) :
    (↑(a.packet θ f) : Multiset ℝ) =
      MeetingRule.output m.F a.left a.right a.first a.next ε f := by
  have casesF : f = MeetingRule.primary a.first ∨ f = MeetingRule.secondary a.first ∨
      f = contact := by
    unfold MeetingRule.primary MeetingRule.secondary
    split <;> cases f <;> simp
  have lab := a.initial.labels
  rcases casesF with rfl | rfl | rfl
  · rw [a.primary,single_coe,lab.primary_out,BinaryChoice.Meeting.choose,ite_eq_left high]
    rfl
  · rw [a.secondary,pieces_coe,lab.secondary_out,BinaryChoice.Meeting.choose,ite_eq_left high]
    rfl
  · rw [a.stationary,single_coe,lab.contact_out,BinaryChoice.Meeting.choose,ite_eq_left high]
    rfl

/-- Superposition only adds the two same-family slots. A zero sum
deletes the front, and a missing secondary sound stays absent. -/
theorem simplified_output (low : a.product < θ) :
    let e := a.choose θ
    a.packet θ (MeetingRule.primary a.first) = single (e.x + e.y) ∧
    a.packet θ (MeetingRule.secondary a.first) = single e.z ∧
    a.packet θ contact = single e.k := by
  obtain ⟨hu,hv,hk⟩ := a.small_branch (θ := θ) ((a.threshold θ).trans_lt low)
  dsimp only
  rw [a.primary,a.secondary,a.stationary,hu,hv,hk]
  by_cases hz : (a.choose θ).z = 0
  · simp [pieces,hz,single]
  · simp [pieces,hz]

/-- Signed projection of the actual spatial order. The same bystanders
occur on both sides, including when a cancellation deletes a wave. -/
theorem signed (θ : ℝ) (rest : Multiset ℝ) :
    BornTags.History.SignedStep ε (a.choose θ) ({a.first.2} + {a.next.2} + rest)
      (↑((a.waves θ).map Prod.snd) + rest) := by
  refine ⟨rest,?_,?_⟩
  · rw [BinaryChoice.Meeting.choose]
    split <;> exact congrArg (· + rest) a.initial.labels.pair.symm
  have packets : (↑((a.waves θ).map Prod.snd) : Multiset ℝ) =
      ↑(a.packet θ (MeetingRule.primary a.first)) +
      ↑(a.packet θ (MeetingRule.secondary a.first)) + ↑(a.packet θ contact) := by
    simp only [waves,List.map_append,List.map_map,Function.comp_def,List.map_id',
      ← Multiset.coe_add,MeetingRule.primary,MeetingRule.secondary]
    split <;> ac_rfl
  rw [packets,a.primary,a.secondary,a.stationary,single_coe,pieces_coe,single_coe]

theorem recorded {d : Diagram} {i : ℕ}
    (ev : d.event i = a.choose θ) (fam : d.primaryFast i = a.fast)
    (before : ∀ f, d.input i f = MeetingRule.input a.first a.next f)
    (after : ∀ f, d.output i f = ↑(a.packet θ f)) : a.Recorded θ d i := by
  have hp : d.primary i = MeetingRule.primary a.first := by rw [Diagram.primary,fam]; rfl
  have hs : d.secondary i = MeetingRule.secondary a.first := by rw [Diagram.secondary,fam]; rfl
  refine ⟨ev,fam,before,?_,?_,?_⟩
  · rw [after,hp,a.primary,single_coe,ev]
  · rw [after,hs,a.secondary,pieces_coe,ev]
  · rw [after,a.stationary,single_coe,ev]

/-- Keep the traces even for empty legs. -/
structure Legs (θ : ℝ) (A B : State) : Prop where
  physical : TwoSounds.Outgoing m (closedBall b D.p.radius) D.u.δ
    a.left A B (a.point θ) (a.strength θ slow) (a.choose θ).l (a.strength θ fast)
  last : a.point θ ∈ closedBall b D.p.radius
  z : Chain G b (closedBall b D.d) (limit ε (a.inputMass slow) (a.strength θ slow))
    a.left ((a.packet θ slow).map (Prod.mk slow)) A
  middle : Chain G b (closedBall b D.d) ε A ((a.packet θ contact).map (Prod.mk contact)) B
  w : Chain G b (closedBall b D.d) (limit ε (a.inputMass fast) (a.strength θ fast))
    B ((a.packet θ fast).map (Prod.mk fast)) (a.point θ)

theorem legs (he : 0 < ε) (θ : ℝ) : ∃ A B, a.Legs θ A B := by
  obtain ⟨A,B,out,last⟩ := a.outgoing θ
  obtain ⟨z,h,w⟩ := prescribed D he a.initial.left last out (a.inputMass slow) (a.inputMass fast)
  refine ⟨A,B,out,last,?_,?_,?_⟩
  · simpa [packet,strength] using z
  · rw [a.stationary]
    exact h
  · simpa [packet,strength] using w

theorem Legs.chain {a : Pair D ε} (h : a.Legs θ A B) :
    Chain G b (closedBall b D.d) (a.bound θ) a.left (a.waves θ) (a.point θ) :=
  ((widen h.z (le_max_left _ _)).append
    (widen h.middle ((limit_ge _ _ _).trans (le_max_left _ _)))).append
    (widen h.w (le_max_right _ _))

theorem chain (he : 0 < ε) (θ : ℝ) :
    Chain G b (closedBall b D.d) (a.bound θ) a.left (a.waves θ) (a.point θ) := by
  obtain ⟨_,_,h⟩ := a.legs he θ
  exact h.chain

theorem before (he : 0 < ε) (θ : ℝ) : (a.waves θ).Pairwise Before := by
  have sound_order (p σ : ℝ) :
      ((pieces ε p σ).map (Prod.mk slow)).Pairwise Before ∧
      ((pieces ε p σ).map (Prod.mk fast)).Pairwise Before := by
    rw [pieces_eq he]
    have h := ordered_before (he.trans_le (limit_ge ε p σ)) σ 0 σ
    rw [ordered,List.pairwise_append,List.pairwise_append] at h
    exact ⟨h.1.1,h.2.1⟩
  rw [waves,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [packet,ite_eq_right (by simp)]
    exact (sound_order _ _).1
  · rw [a.stationary,single]
    split <;> simp
  · intro v hv w hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    exact .inl (by simp [rank])
  · rw [packet,ite_eq_right (by simp)]
    exact (sound_order _ _).2
  · intro v hv w hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    rcases List.mem_append.mp hv with hv | hv <;>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv <;> exact .inl (by simp [rank])

/-- A nonphysical front carries both traces, the same lift as the
physical packet and the common nonphysical speed. -/
structure Residual where
  left : State
  right : State
  x : ℝ
  speed : ℝ
  ne : left ≠ right

def Residual.size (j : Residual) := dist j.left j.right

def residualFront (θ x c : ℝ) : Option Residual :=
  if h : a.point θ = a.right then none else some ⟨a.point θ,a.right,x,c,h⟩

theorem residual_none (θ x c : ℝ) : a.residualFront θ x c = none ↔ a.point θ = a.right := by
  unfold residualFront
  split <;> simp_all

theorem accurate_end (high : θ ≤ a.product) (x c : ℝ) :
    a.point θ = a.right ∧ a.residualFront θ x c = none := by
  rw [a.residual_none,BinaryChoice.Meeting.point,ite_eq_left high]
  exact ⟨rfl,rfl⟩

theorem residual_some {j : Residual} (hj : a.residualFront θ x c = some j) :
    j.left = a.point θ ∧ j.right = a.right ∧ j.x = x ∧ j.speed = c ∧
    0 < j.size ∧ j.size ≤ D.u.K * a.product ∧ a.product < θ := by
  have below : a.product < θ := by
    by_contra! high
    have eq : a.point θ = a.right := by rw [BinaryChoice.Meeting.point,ite_eq_left high]
    rw [(a.residual_none θ x c).mpr eq] at hj
    contradiction
  have h := a.residual θ
  rw [ite_eq_right below.not_ge] at h
  unfold residualFront at hj
  split at hj
  · contradiction
  · rename_i ne
    cases hj
    exact ⟨rfl,rfl,rfl,rfl,dist_pos.mpr ne,h,below⟩

/-- Concrete physical fronts at one lift, ending at the left trace of
the optional residual. Each entry includes its actual two states. -/
structure After (θ x : ℝ) where
  row : List LaunchSpeeds.Front
  path : LaunchSpeeds.Path G b (closedBall b D.d) (a.bound θ) a.left row (a.point θ)
  labels : row.map LaunchSpeeds.Front.wave = a.waves θ
  lift : ∀ f ∈ row, f.x = x
  ordered : row.Pairwise fun f g => f.nominal G < g.nominal G

theorem after (he : 0 < ε) (θ x : ℝ) : Nonempty (a.After θ x) := by
  obtain ⟨row,path,labels,lift⟩ := of_chain (a.chain he θ) x
  exact ⟨⟨row,path,labels,lift,path.speeds D.bounds (by rw [labels]; exact a.before he θ)⟩⟩

namespace After
variable {a : Pair D ε} (h : a.After θ x)

theorem faster (hc : m.J ≤ c) (f : LaunchSpeeds.Front) (hf : f ∈ h.row) :
    f.nominal G < c :=
  ((h.path.band D.bounds hf).upper (zero_lt_one.trans_le m.one)).trans_le hc

theorem stage_eq (f : Family) :
    stage h.row f = Crossings.packet x (a.packet θ f) := by
  have proj (s : List LaunchSpeeds.Front) (hx : ∀ g ∈ s, g.x = x) :
      stage s f = (s.map LaunchSpeeds.Front.wave).filterMap fun w =>
        if w.1 = f then some ⟨x,w.2⟩ else none := by
    induction s with
    | nil => rfl
    | cons g s ih =>
      have eq := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
      simp only [stage,List.filterMap_cons,List.map_cons,hx g List.mem_cons_self] at eq ⊢
      rw [eq]
  rw [proj _ h.lift,h.labels]
  cases f <;> simp [waves,List.filterMap_map,Crossings.packet]

theorem signs (f : Family) : localSigns x (stage h.row f) = a.packet θ f := by
  rw [h.stage_eq]
  simp [localSigns,atSite,Crossings.packet,List.filter_map,Function.comp_def]

theorem signed (rest : Multiset ℝ) :
    BornTags.History.SignedStep ε (a.choose θ) ({a.first.2} + {a.next.2} + rest)
      (↑((h.row.map LaunchSpeeds.Front.wave).map Prod.snd) + rest) := by
  rw [h.labels]
  exact a.signed θ rest

end After
end Pair

variable {s : List LaunchSpeeds.Front} {i j : ℕ} {d δ t T : ℝ} {V : ℕ → ℝ}

/-- A later pair can be given directly by its three small traces and
two physical edges. No sampling or flight hypothesis is used here. -/
def Box.meeting (D : Box m) {y : State} {f g : Family × ℝ}
    (hl : l ∈ closedBall b (min D.u.radius D.q.radius))
    (hy : y ∈ closedBall b (min D.u.radius D.q.radius))
    (hr : r ∈ closedBall b (min D.u.radius D.q.radius))
    (one : Edge G b (2*ε) l f y) (two : Edge G b (2*ε) y g r)
    (ok : MeetingRule.Allowed f g) : Pair D ε :=
  ⟨l,y,r,f,g,hl,hy,hr,one,two,ok⟩

/-- The selected occurrences may straddle the seam. The ordered output
is based at the lift of the faster incoming track. -/
structure Replacement (D : Box m) (s : List LaunchSpeeds.Front) (ε θ : ℝ) where
  i : ℕ
  j : ℕ
  x : ℝ
  pair : Pair D ε
  next : Next s i j
  link : (entry s i).right = (entry s j).left
  left : pair.left = (entry s i).left
  middle : pair.middle = (entry s i).right
  right : pair.right = (entry s j).right
  one : pair.first = (entry s i).wave
  two : pair.next = (entry s j).wave
  mesh : 0 < ε
  threshold : 0 < θ
  after : pair.After θ x

theorem Box.arrival (D : Box m) (he : 0 < ε) (hθ : 0 < θ)
    (small : d ≤ min D.u.radius D.q.radius)
    (launch : Launch G s m.J c δ V) (layout : LaunchSpeeds.Layout G s x)
    (path : LaunchSpeeds.Path G b (closedBall b d) ε l s l)
    (first : ((scene G s).withSpeeds V).First t)
    (hit : (i,j) ∈ ((scene G s).withSpeeds V).arrivals t) :
    ∃ e : Replacement D s ε θ, e.i = i ∧ e.j = j ∧
      e.x = (((scene G s).withSpeeds V).track i).x t := by
  have sub := closedBall_subset_closedBall (x := b) small
  obtain ⟨adj,link,acc⟩ := D.q.arrival (sub.trans (closedBall_subset_closedBall
    (min_le_right _ _))) launch layout path first hit
  obtain ⟨hi,hj,_⟩ := Scene.mem_arrivals.mp hit
  obtain ⟨hl,hy,f⟩ := path.member (entry_mem (G := G) (s := s) hi)
  obtain ⟨_,hr,g⟩ := path.member (entry_mem (G := G) (s := s) hj)
  rw [← link] at g
  have le : ε ≤ 2*ε := by linarith
  let a := D.meeting (sub hl) (sub hy) (sub hr) (widen_edge f le) (widen_edge g le) acc.allowed
  obtain ⟨after⟩ := a.after he θ ((((scene G s).withSpeeds V).track i).x t)
  exact ⟨⟨i,j,_,a,adj,link,rfl,rfl,rfl,rfl,rfl,he,hθ,after⟩,rfl,rfl,rfl⟩

namespace Replacement
variable (e : Replacement D s ε θ)

/-- The actual incoming and outgoing signed lists at this site. -/
theorem site (launch : Launch G s m.J c δ V)
    (first : ((scene G s).withSpeeds V).First t)
    (hit : (e.i,e.j) ∈ ((scene G s).withSpeeds V).arrivals t)
    (atX : ((scene G s).withSpeeds V).site e.i t = Int.fract e.x) (f : Family) :
    (↑(localSigns e.x ((MeetingRule.paths G s V f).map (Crossings.snapshot t))) :
      Multiset ℝ) = MeetingRule.input e.pair.first e.pair.next f ∧
    localSigns e.x (stage e.after.row f) = e.pair.packet θ f := by
  rw [e.one,e.two]
  exact ⟨MeetingRule.site_input launch first hit atX f,e.after.signs f⟩

theorem signed (rest : Multiset ℝ) :
    BornTags.History.SignedStep ε (e.pair.choose θ)
      ({(entry s e.i).wave.2} + {(entry s e.j).wave.2} + rest)
      (↑((e.after.row.map LaunchSpeeds.Front.wave).map Prod.snd) + rest) := by
  rw [← e.one,← e.two]
  exact e.after.signed rest

/-- Each output gets a distinct fresh natural label, in spatial order.
The optional final entry has speed c and the size of the actual jump. -/
def outputs (c : ℝ) : List (ℝ × ℝ) :=
  e.after.row.map (fun f => (f.nominal G,f.wave.2)) ++
    (e.pair.residualFront θ e.x c).toList.map (fun j => (j.speed,j.size))

def result (F : Scene ℕ) (c : ℝ) : Scene ℕ where
  labels := ((F.labels.erase e.i).erase e.j) ∪ Finset.Ico s.length (s.length + (e.outputs c).length)
  x n := if n < s.length then F.x n else e.x
  speed n := if n < s.length then F.speed n else ((e.outputs c)[n-s.length]?.getD (0,0)).1
  σ n := if n < s.length then F.σ n else ((e.outputs c)[n-s.length]?.getD (0,0)).2

theorem fresh (F : Scene ℕ) (c : ℝ) (n : ℕ) (hn : n < (e.outputs c).length) :
    let H := e.result F c
    s.length + n ∈ H.labels ∧ H.x (s.length+n) = e.x ∧
    (H.speed (s.length+n),H.σ (s.length+n)) = (e.outputs c)[n] := by
  have ge : s.length ≤ s.length + n := Nat.le_add_right _ _
  refine ⟨Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨ge,Nat.add_lt_add_left hn _⟩),?_,?_⟩
  · exact ite_eq_right ge.not_gt
  · simp [result,ge.not_gt,List.getElem?_eq_getElem hn]

theorem physical (F : Scene ℕ) (c : ℝ) (n : ℕ) (hn : n < e.after.row.length) :
    let H := e.result F c
    s.length + n ∈ H.labels ∧ H.x (s.length+n) = e.x ∧
    (H.speed (s.length+n),H.σ (s.length+n)) =
      (e.after.row[n].nominal G,e.after.row[n].wave.2) := by
  have lt : n < (e.after.row.map (fun f => (f.nominal G,f.wave.2))).length := by
    simpa only [List.length_map] using hn
  have h := e.fresh F c n (by
    rw [outputs,List.length_append]
    exact lt.trans_le (Nat.le_add_right _ _))
  simpa only [outputs,List.getElem_append_left lt,List.getElem_map] using h

theorem residual (F : Scene ℕ) {j : Pair.Residual}
    (hj : e.pair.residualFront θ e.x c = some j) :
    let H := e.result F c
    let n := s.length + e.after.row.length
    n ∈ H.labels ∧ H.x n = e.x ∧ H.speed n = c ∧ H.σ n = dist e.pair.right (e.pair.point θ) := by
  obtain ⟨hl,hr,_,speed,_⟩ := e.pair.residual_some hj
  obtain ⟨mem,loc,eq⟩ := e.fresh F c e.after.row.length (by simp [outputs,hj])
  simp [outputs,hj,List.getElem_append_right,Pair.Residual.size,hl,hr,speed] at eq
  exact ⟨mem,loc,eq.1,eq.2.trans (dist_comm _ _)⟩

theorem local_result {F : Scene ℕ} (c : ℝ)
    (size : ∀ n ∈ F.labels, n < s.length) (h : F.Incoming (e.i,e.j))
    (site : F.site e.i 0 = Int.fract e.x) :
    F.Local (e.result F c) (F.site e.i 0) := by
  constructor
  · intro n hn away
    have ni : n ≠ e.i := fun eq => away (by rw [eq])
    have nj : n ≠ e.j := fun eq => away (by rw [eq]; exact h.same)
    refine ⟨Finset.mem_union_left _ (Finset.mem_erase.mpr
      ⟨nj,Finset.mem_erase.mpr ⟨ni,hn⟩⟩),?_⟩
    simp [result,size n hn]
  · intro n hn away
    rcases Finset.mem_union.mp hn with old | new
    · have mem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase old)
      exact ⟨mem,by simp [result,size n mem]⟩
    · have ge := (Finset.mem_Ico.mp new).1
      exact (away (by rw [site,Scene.site_zero]; simp [result,ge.not_gt])).elim

end Replacement

/-- The first replacement rule. Its data store the physical traces and
the event. On the next launch bystander speeds would be reset to their
nominal values. The rule here only processes the first pair. -/
def tracker (D : Box m) (s : List LaunchSpeeds.Front) (ε θ c : ℝ) :
    Tracker ℕ (Option (Replacement D s ε θ)) where
  initial := scene G s
  data := none
  nominal
    | none => (scene G s).speed
    | some e => (e.result (scene G s) c).speed
  ε := ε
  c := c
  solve _ prev F ij next H := ∃ e : Replacement D s ε θ,
    prev = none ∧ next = some e ∧ ij = (e.i,e.j) ∧
    F.labels = (scene G s).labels ∧ F.σ = (scene G s).σ ∧ F.Incoming ij ∧
    F.x e.i = e.x ∧ H = e.result F c

/-- The alternative at the horizon, with a genuine one-event prefix
for any selected member of the first simultaneous group. -/
def Executes (D : Box m) (s : List LaunchSpeeds.Front) (ε θ c T : ℝ) : Prop :=
  let A := tracker D s ε θ c
  ∃ V, A.Tuned A.data A.initial V ∧ Launch G s m.J c ε V ∧
    let F := (scene G s).withSpeeds V
    (F.Clear T ∧ A.Finished T 0 A.data (F.move T)) ∨
    ∃ t ≤ T, F.First t ∧ A.Prefix T 0 t A.data (F.move t) (F.arrivals t) ∧
      ∀ i j, (i,j) ∈ F.arrivals t → ∃ e : Replacement D s ε θ,
        e.i = i ∧ e.j = j ∧ e.x = (F.track i).x t ∧
        A.Prefix T 1 t (some e) (e.result (F.move t) c) ((F.arrivals t).erase (i,j))

variable {U : Profile} {P : Sampling.Plan m.F U} {n : ℕ}

theorem first_flight (D : Box m) (he : 0 < ε) (hθ : 0 < θ)
    (small : d ≤ min D.u.radius D.q.radius) (init : Initial m P n ε d s)
    (c : ℝ) (hT : 0 < T) : Executes D s ε θ c T := by
  let A := tracker D s ε θ c
  obtain ⟨V,tuned,launch,flight⟩ := init.first_flight A rfl he hT
  refine ⟨V,tuned,launch,?_⟩
  rcases flight with clear | ⟨t,le,first,pre⟩
  · exact .inl clear
  refine .inr ⟨t,le,first,pre,?_⟩
  intro i j hit
  obtain ⟨e,hi,hj,hx⟩ := D.arrival he hθ small launch init.layout init.path first hit
  subst i j
  refine ⟨e,rfl,rfl,hx,pre.replace hit ?_ ?_⟩
  · exact ⟨e,rfl,rfl,rfl,rfl,rfl,pre.pending.incoming _ hit,hx.symm,rfl⟩
  · apply e.local_result c (fun _ hn => Finset.mem_range.mp hn) (pre.pending.incoming _ hit)
    rw [Scene.site_zero,hx]
    rfl

namespace Box

/-- A single input radius for launch, recognition and both solvers. -/
def radius (D : Box m) := min D.d (min D.u.radius D.q.radius)

theorem pos (D : Box m) : 0 < D.radius :=
  lt_min D.positive (lt_min D.u.positive D.q.positive)

theorem launch_bounds (D : Box m) : Bounds G (closedBall b D.radius) m.J := by
  have sub := closedBall_subset_closedBall (x := b) (min_le_left D.d (min D.u.radius D.q.radius))
  exact ⟨fun _ h => D.bounds.sound _ (sub h),
    fun _ hl _ hr => D.bounds.strict _ (sub hl) _ (sub hr)⟩

/-- The launch induction from LaunchSpeeds.initial_radius with just
the adjacent chains as input. Only values at the cuts enter. -/
theorem of_adjacent (D : Box m) (p : Sampling.Plan m.F U) (n : ℕ) (he : 0 < ε)
    (anchor : U ((p.grid n).grid.cut 0) ∈ closedBall b D.radius)
    (adj : ∀ i ∈ (p.grid n).grid.I,
      Chain G b (closedBall b D.radius) ε (U ((p.grid n).grid.cut i))
        (p.nodeFronts n ε ((p.grid n).node i)) (U ((p.grid n).grid.cut (i+1)))) :
    ∃ s, Initial m p n ε D.radius s := by
  let d := D.radius
  have B := D.launch_bounds
  let q := p.grid n
  let cut := fun i => U (q.grid.cut i)
  let waves := fun i => p.nodeFronts n ε (q.node i)
  have node (i : ℕ) (hi : i ∈ q.grid.I) :
      ∃ s : List Front, Path G b (closedBall b d) ε (cut i) s (cut (i+1)) ∧
        s.map Front.wave = waves i ∧ (∀ f ∈ s, f.x = q.lift i) ∧
        s.Pairwise (fun f g => f.nominal G < g.nominal G) := by
    obtain ⟨row,path,labels,lift⟩ := of_chain (adj i hi) (q.lift i)
    refine ⟨row,path,labels,lift,path.speeds B ?_⟩
    obtain ⟨hz,hk,hw⟩ := p.node_atoms n hi
    rw [labels]
    simp only [Sampling.Plan.nodeFronts,Sampling.Plan.pieces,hz,hk,hw]
    exact ordered_before he _ _ _
  choose! packet step using node
  let row := fun k => (List.range k).flatMap packet
  have build (k : ℕ) (hk : k ≤ q.grid.n) :
      Path G b (closedBall b d) ε (cut 0) (row k) (cut k) ∧
      (row k).map Front.wave = (List.range k).flatMap waves ∧
      (∀ f ∈ row k, f.x ∈ Ico (q.grid.cut 0) (q.grid.cut k)) ∧
      (row k).Pairwise (fun f g => f.x < g.x ∨ (f.x = g.x ∧ f.nominal G < g.nominal G)) := by
    induction k with
    | zero =>
      exact ⟨.nil anchor,rfl,by simp [row],by simp [row]⟩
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

/-- Direct interface to Sampling.Plan.adjacent_states for profiles
small on the line. The period chain supplies the initial trace. -/
theorem of_profile (D : Box m) :
    ∃ ρ > 0, ∀ {U : Profile}, (∀ x, U x ∈ closedBall b ρ) →
      ∀ (p : Sampling.Plan m.F U) (n : ℕ) (ε : ℝ), 0 < ε →
      ∃ s, Initial m p n ε D.radius s ∧
        ∀ θ > 0, ∀ c T : ℝ, 0 < T → Executes D s ε θ c T := by
  obtain ⟨ρ,hρ,build⟩ := Sampling.Plan.adjacent_states m (closedBall_mem_nhds _ D.pos)
  refine ⟨ρ,hρ,?_⟩
  intro U inside p n ε he
  obtain ⟨nodes,period⟩ := build inside p n ε he
  obtain ⟨s,init⟩ := D.of_adjacent p n he period.left nodes
  exact ⟨s,init,fun _ hθ c _ hT => first_flight D he hθ (min_le_right _ _) init c hT⟩

/-- The same conclusion with smallness tested solely on the finite
row, including its closing cut. The radius is uniform in the plan,
mesh index, fan tolerance, threshold and time horizon. -/
theorem of_cuts (D : Box m) :
    ∃ ρ ∈ Ioc 0 D.radius, ∀ {U : Profile} (p : Sampling.Plan m.F U) (n : ℕ),
      (∀ i ≤ (p.grid n).grid.n, U ((p.grid n).grid.cut i) ∈ closedBall b ρ) →
      ∀ ε > 0, ∃ s, Initial m p n ε D.radius s ∧
        ∀ θ > 0, ∀ c T : ℝ, 0 < T → Executes D s ε θ c T := by
  obtain ⟨r,hr,cut⟩ := chain_radius m (closedBall_mem_nhds _ D.pos)
  refine ⟨min r D.radius,⟨lt_min hr D.pos,min_le_right _ _⟩,?_⟩
  intro U p n small ε he
  have sub := closedBall_subset_closedBall (x := b) (min_le_left r D.radius)
  have anchor := closedBall_subset_closedBall (min_le_right r D.radius) (small 0 (Nat.zero_le _))
  have adj (i : ℕ) (hi : i ∈ (p.grid n).grid.I) :
      Chain G b (closedBall b D.radius) ε (U ((p.grid n).grid.cut i))
        (p.nodeFronts n ε ((p.grid n).node i)) (U ((p.grid n).grid.cut (i+1))) := by
    obtain ⟨hz,hk,hw⟩ := p.node_atoms n hi
    simp only [Sampling.Plan.nodeFronts,Sampling.Plan.pieces,hz,hk,hw]
    have lt := (p.grid n).grid.mem_I.mp hi
    exact cut _ (sub (small i lt.le)) _ (sub (small (i+1) lt)) ε he
  obtain ⟨s,init⟩ := D.of_adjacent p n he anchor adj
  exact ⟨s,init,fun _ hθ c _ hT => first_flight D he hθ (min_le_right _ _) init c hT⟩

end Box

/-- The first physical step from a small sampled row. Taking c = m.J
puts the common residual speed strictly above all physical speeds by
Launch.below and Pair.After.faster. -/
theorem first_step (m : GasSolver G b) :
    ∃ D : Box m, ∃ ρ ∈ Ioc 0 D.radius, ∀ {U : Profile} (p : Sampling.Plan m.F U) (n : ℕ),
      (∀ i ≤ (p.grid n).grid.n, U ((p.grid n).grid.cut i) ∈ closedBall b ρ) →
      ∀ ε > 0, ∃ s, Initial m p n ε D.radius s ∧
        ∀ θ > 0, ∀ c T : ℝ, 0 < T → Executes D s ε θ c T := by
  obtain ⟨D⟩ := exists_box m
  exact ⟨D,D.of_cuts⟩

end FirstStep
end PeriodicEuler
end
end
