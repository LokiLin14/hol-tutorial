Theory distributedSystems
Ancestors arithmetic list relation

(* INTRODUCTION
This is my own replication of the Marin Kleppmann's example of proving the 
[Correctness proofs of distributed systems with Isabelle/HOL](https://www.youtube.com/watch?v=Uav5jWHNghY). 
The tutorial is also viewable in text form on his blog [here](https://martin.kleppmann.com/2022/10/12/verifying-distributed-systems-isabelle.html). 

The techniques are quite simple. We define a distributed system as a list of principles. The principles may 
receive user input, messages from other principles, and timeouts. A principle can also send messages to other 
principles. The network is unordered and may duplicate and drop messages. Time is modelled in a discrete fashion. 
Where at each timestep one principle can receive something and optionally send something. 

The tutorial only models safety but not progress so we don't need to reason around fairness and only reason that
some dangerous state is unreachable. 
*)

(* DEFINING THE MODEL 
In this section, we define the state of the distributed system, the individual the individual principle's state function, 
and the notion of a valid execution of the distributed system. 

In this distributed system, we'll model it as a fixed set of principles. This is analogous to when a company has a 
set amount of servers and we're only proving that the algorithm is safe till the next infrastructure change. The distributed
system we'll be parametric on the number of principles, and the state of the distributed system will be a list of principle states
with the length of the list equal to the number of principles. 

A principal's step function takes in the ID of the principal, its current state, and an event
(user request, message, or timeout). It returns the next state and a list of outgoing messages.
The local algorithm is deterministic and always returns an outcome. Ignoring an event can be
modelled by returning the unchanged state and an empty message list. 
*)

(* A system state contains one local state per principal. *)
Type system_state = ``:'s list``;

Definition valid_system_state_def:
  valid_system_state n (states : 's system_state) <=>
    LENGTH states = n
End

Datatype:
  event = Request 'req | Receive num 'msg | Timeout
End

(* Arguments: principal ID, current state, event.
   Result: next state and outgoing messages.
   Each outgoing message is a (recipient ID, payload) pair. *)
Type local_step =
  ``:num -> 's -> 'event -> ('s # (num # 'msg) list)``;

(* History entries are (sender ID, recipient ID, payload).
   The history is retained, allowing repeated delivery. *)
Definition system_step_def:
  system_step n step states sent states' sent' <=>
    valid_system_state n states /\
    ?i ev next outgoing.
      i < n /\
      (case ev of
         Request request => T
       | Receive sender msg => MEM (sender, i, msg) sent
       | Timeout => T) /\
      step i (EL i states) ev = (next, outgoing) /\
      states' = LUPDATE next i states /\
      sent' = sent ++ MAP (\(recipient, msg). (i, recipient, msg)) outgoing
End

(*
Let's use these definitions to model a simple centralised acceptor algorithm. 

Principle 0 will be the acceptor.
Principles 1 - n are proposers. 

When a proposer receives a user message, it will propose that value to the acceptor. 
If this is the first proposal the acceptor has seen, it will accept that value and respond
with 'Accept value‘. Otherwise, if the acceptor has already accepted another value it will
instead respond with ‘Accept other_value’. 
When the proposer receives an ‘Accept value’ message, it will change it's state to ‘Accept value’. 

The safety property of this algorithm is that no two principles will accept different values. 
*)

Datatype:
  consensus_state = Null | Accepted 'value
End

Datatype:
  consensus_message = Propose 'value | Accept 'value
End

(* Keep the first proposed value, and reply with the stored value. *)
Definition acceptor_step_def:
  acceptor_step state ev =
    case ev of
      Receive sender (Propose value) =>
        (case state of
           Null => (Accepted value, [(sender, Accept value)])
         | Accepted stored => (state, [(sender, Accept stored)]))
    | _ => (state, [])
End

(* Requests go to node 0; acceptance messages record the chosen value. *)
Definition proposer_step_def:
  proposer_step state ev =
    case ev of
      Request value => (state, [(0, Propose value)])
    | Receive sender (Accept value) => (Accepted value, [])
    | _ => (state, [])
End

Definition consensus_step_def:
  consensus_step id state ev =
    if id = 0 then acceptor_step state ev
    else proposer_step state ev
End

(* RTC is reflexive-transitive closure: zero or more system steps. *)
Definition consensus_reachable_def:
  consensus_reachable n states sent <=>
    RTC (\(before, history) (after, history').
           system_step n consensus_step before history after history')
        (REPLICATE n Null, []) (states, sent)
End

(* Accepted values are backed by the acceptor's messages, those messages
   agree with its current state, and only the acceptor sends Accept. *)
Theorem consensus_invariant:
  !n states sent.
    consensus_reachable n states sent ==>
    (!v. MEM (Accepted v) states ==>
         ?recipient. MEM (0, recipient, Accept v) sent) /\
    (!v recipient. MEM (0, recipient, Accept v) sent ==>
                   EL 0 states = Accepted v) /\
    (!sender recipient v. MEM (sender, recipient, Accept v) sent ==>
                          sender = 0)
Proof
  gen_tac >> 
  PURE_REWRITE_TAC[consensus_reachable_def] >>
  CONV_TAC (HO_REWR_CONV (GSYM pairTheory.ELIM_PFORALL)) >>
  PURE_REWRITE_TAC[pairTheory.PAIR] >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >>
  conj_tac
  >- (
    fs[]
  )
  >- (
    simp[pairTheory.FORALL_PROD] >>
    map_every qx_gen_tac
      [`states`, `sent`, `states'`, `sent'`] >>
    strip_tac >>
    qpat_x_assum
      `system_step n consensus_step states sent states' sent'`
      (strip_assume_tac o REWRITE_RULE[system_step_def]) >>
    Cases_on `i = 0`
    >- (
      Cases_on `ev`
      >-( (* User request message *)
        fs[consensus_step_def, acceptor_step_def] >>
        `states' = states` 
          by metis_tac[valid_system_state_def, LUPDATE_SAME, EL] >> 
        fs[] >> 
        metis_tac[]  
      )
      >-(
        Cases_on `m`
        >- (
          (* Propose value *)
          Cases_on `EL 0 states` 
          >-(
            gvs[consensus_step_def, acceptor_step_def, MAP] >> 
            rpt strip_tac 
            >-( 
              `Accepted v' = Accepted v`
                by metis_tac[MEM_LUPDATE_E] >>
              fs[] 
            )
            >-(
              metis_tac[EL_LUPDATE, EL, valid_system_state_def]
            )
            >-(
              (* Only node 0 sends Accept messages. *)
              metis_tac[]
            )
          )
          >-(
            gvs[consensus_step_def, acceptor_step_def, MAP] >> 
            `states = LUPDATE (HD states) 0 states` 
              by metis_tac[valid_system_state_def, LUPDATE_SAME, EL] >> 
            conj_tac 
            >- (
              (* First invariant *)
              metis_tac[]
            )
            >- (
              rpt strip_tac >> metis_tac[] 
            )  
          )
        )
        >- (
          (* Accept value: ignored by the acceptor *)
          fs[consensus_step_def, acceptor_step_def] >>
          `states' = states` 
            by metis_tac[valid_system_state_def, LUPDATE_SAME, EL] >> 
          fs[] >> 
          metis_tac[]  
        )
      )
      >-( (* Timeout message *)
        fs[consensus_step_def, acceptor_step_def] >>
        `states' = states` 
          by metis_tac[valid_system_state_def, LUPDATE_SAME, EL] >> 
        fs[] >> 
        metis_tac[]  
      )
    )
    >- (
      (* i <> 0: proposer *)
      Cases_on `ev`
      >~ [`Request value`]
      >- (
        fs[consensus_step_def, proposer_step_def] >>
        `states' = states` 
          by metis_tac[valid_system_state_def, LUPDATE_SAME, EL] >> 
        gvs[MEM_LUPDATE_E, MAP] >> 
        rpt strip_tac >> metis_tac[] 
      )
      >~ [`Receive sender msg`]
      >- (
        fs[consensus_step_def, proposer_step_def] >>
        Cases_on `msg` 
        >~[`Propose v8`]
        >-(
          gvs[] >> 
          `states = LUPDATE (EL i states) i states` 
            by metis_tac[valid_system_state_def, LUPDATE_SAME, EL] >> 
          metis_tac[]
        )
        >~[`Accept v8`]
        >-(
          gvs[] >>
          `sender = 0` by metis_tac[] >>
          `HD (LUPDATE (Accepted v8) i states) = HD states`
            by metis_tac[EL_LUPDATE, EL] >>
          conj_tac
          >-(
            (* Old accepted states retain their witnesses; the new state
               is justified by the message just received from node 0. *)
            rpt strip_tac >>
            imp_res_tac MEM_LUPDATE_E >> fs[] >> metis_tac[]
          )
          >-(
            (* The acceptor's state and the message history are unchanged. *)
            rpt strip_tac >> metis_tac[]
          )
        )
      )
      >~ [`Timeout`]
      >- (
        fs[consensus_step_def, proposer_step_def] >>
        `states' = states` 
          by metis_tac[valid_system_state_def, LUPDATE_SAME, EL] >> 
        fs[] >> 
        metis_tac[]  
      )
    )
  )
QED

Theorem consensus_safety:
  !n states sent v w.
    consensus_reachable n states sent /\
    MEM (Accepted v) states /\
    MEM (Accepted w) states ==>
    v = w
Proof
  rpt strip_tac >> 
  drule_then strip_assume_tac consensus_invariant >> 
  `?recipient0. MEM (0, recipient0, Accept v) sent`
    by metis_tac[] >>
  `EL 0 states = Accepted v`  
    by metis_tac[] >>  
  `?recipient1. MEM (0, recipient1, Accept w) sent`
    by metis_tac[] >>
  `EL 0 states = Accepted w`  
    by metis_tac[] >>  
  fs[] 
QED
