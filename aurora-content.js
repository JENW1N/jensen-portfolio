/* Public case-study content. Research files and private paths stay out of this module. */
window.AuroraStory = {
  title: "AURORA",
  subtitle: "Learning to fold with two arms",
  period: "December 2025–April 2026",
  reportUrl: "assets/aurora/aurora-final-engineering-report.pdf",
  summary: {
    anchor: "overview",
    lead: "We built a dual-arm robotics capstone around a deceptively difficult household task: picking up unarranged fabric and turning it into a folded shirt.",
    paragraphs: [
      "AURORA brought mechanical design, camera input, servo control, and learned manipulation into one project. Working with Grant Huffman, I focused on software integration, vision, policy work, and documentation; Grant led CAD and mechanical fabrication. We shared electrical integration and testing.",
      "The project ran from a December concept to an April 29 T-shirt demonstration. The final report records a completed fold without manual alignment or intervention after loading. That is the result we can point to. Repeatable performance across different garments remained work to do."
    ],
    highlights: ["Two-arm manipulation", "Three camera views", "ACT policy at demonstration", "One garment category demonstrated"],
    references: [{ id: "final-report", anchor: "§5.1; Appendix A.7", label: "Final report · outcome and team roles" }]
  },
  timeline: [
    {
      anchor: "project-plan", date: "December 10, 2025", title: "Plan the whole process", status: "Planned start",
      paragraphs: ["Our schedule divided the project into research and design, building and integration, then testing and refinement. April 29 was the demonstration deadline. The plan gave us a way to coordinate software and fabrication, rather than treating a finished mechanical assembly as the starting point for programming."],
      references: [{ id: "january-proposal", anchor: "Project Timeline", label: "Proposal · planned schedule" }]
    },
    {
      anchor: "december-concept", date: "December 12, 2025", title: "A household task becomes a robotics problem", status: "Concept",
      paragraphs: ["The first written concept proposed two servo-driven arms on a compact hub, with cameras on the arms and above the workspace. We wanted to handle clothing without asking someone to flatten it first. A Raspberry Pi and a Physical Intelligence model were proposed components, not an already working system."],
      references: [{ id: "december-concept", anchor: "Main concept narrative", label: "December concept report" }]
    },
    {
      anchor: "problem-selection", date: "January 8–22, 2026", title: "Choose the problem and challenge the assumptions", status: "Research",
      paragraphs: ["We compared laundry folding with portable dishwashing and assistance for visually impaired users. Laundry offered a clear manipulation challenge. Prior-art research exposed the importance of garment placement, while recorded feedback pushed us to think harder about footprint, usefulness, and stability when an arm extends away from its base."],
      references: [{ id: "problem-research", anchor: "Problem matrix; expert feedback", label: "Problem-selection worksheets" }]
    },
    {
      anchor: "user-research", date: "January 2026", title: "Translate the idea into user questions", status: "Research plan",
      paragraphs: ["Our market-research work asked about folding time, purchase price, available space, and comfort with a stationary appliance. We drafted a household survey and interview questions. These documents establish what we wanted to learn; they do not establish a completed large-scale survey or a validated market size."],
      references: [{ id: "market-research", anchor: "Research Plan; Research Tool", label: "Market-research plan" }]
    },
    {
      anchor: "testable-goals", date: "January 30, 2026", title: "Make success measurable", status: "Proposal",
      paragraphs: ["The proposal set ambitious goals: no intervention after loading, four garment categories, a 95% success target, and a timed folding task. Turning those ideas into a proposed test protocol mattered. It also created a distinction we would need to preserve later: a design target is not a measured result."],
      references: [{ id: "january-proposal", anchor: "Performance Benchmarks", label: "Written proposal · targets" }]
    },
    {
      anchor: "team-ownership", date: "February 1, 2026", title: "Give each discipline an owner", status: "Expanded proposal",
      paragraphs: ["The expanded proposal assigned software, vision, model integration, and documentation to me, and mechanical CAD, fabrication, kinematics, and torque analysis to Grant. Wiring, power, and testing crossed that boundary. The division helped us make progress in parallel while keeping responsibility for the complete system shared."],
      references: [{ id: "expanded-proposal", anchor: "Concept tables; Team Responsibilities", label: "Expanded proposal · ownership" }]
    },
    {
      anchor: "design-specifications", date: "February 5, 2026", title: "Write down the constraints", status: "Design specification",
      paragraphs: ["We formalized requirements for reach, size, cost, power, vision, and fabrication. The arms needed enough articulation to manipulate fabric, and custom parts needed to fit a consumer printer. Safety provisions and a build-test schedule became part of the design, alongside the headline autonomy goal."],
      references: [{ id: "design-specifications", anchor: "Design Criteria; Design Constraints", label: "Design specifications" }]
    },
    {
      anchor: "cost-revision", date: "February 9, 2026", title: "Let the parts list correct the budget", status: "Concept revision",
      paragraphs: ["The detailed component plan paired two arms with three cameras and a printed structure. Its listed hardware cost reached about $351, exceeding the original $249 target. We revised the pricing assumption toward $400. The useful lesson was the correction itself: sourcing real components changed what our initial concept could promise."],
      references: [{ id: "concept-development", anchor: "Product Description; Bill of Materials", label: "Concept document · February 9 body date" }]
    },
    {
      anchor: "architecture-choice", date: "February–March 2026", title: "Choose coordinated arms over handling fixtures", status: "Design comparison",
      paragraphs: ["The selection documents compare conveyor feeding, a single arm with a turntable, and a dual-arm hub. We favored two arms because coordinated grasping could support fabric without adding a fixture that someone would have to load carefully. These were design comparisons, not a measured competition between finished products."],
      references: [{ id: "design-selection", anchor: "§1.1–1.4", label: "Concept selection · alternatives" }]
    },
    {
      anchor: "system-integration", date: "February–April 2026", title: "Connect the physical and learned systems", status: "Build and integration",
      paragraphs: ["The integration work brought camera observations, joint state, learned actions, calibration, and serial servo commands into the same loop. CAD and electrical diagrams documented the parallel mechanical work. The final report preserves that architecture, although the original scheduled task dates should not be mistaken for a day-by-day build log."],
      references: [{ id: "final-report", anchor: "§3.2; §4; Appendices A.1–A.4, A.8–A.10", label: "Final report · system architecture" }]
    },
    {
      anchor: "paddle-study", date: "April 17, 2026", title: "Explore another end effector", status: "Analytical extension",
      paragraphs: ["A paddle attachment opened a different control problem: intercepting a moving ball. A calculations sheet explored paddle pose, Jacobians, ball flight, and controlled swings, alongside cloth geometry and load sharing. It records mathematical exploration, not proof that all those models were implemented in a running controller."],
      references: [{ id: "poster-calculations", anchor: "Pages 1–2", label: "Paddle and laundry calculations · PDF date" }]
    },
    {
      anchor: "april-draft", date: "April 23, 2026", title: "Keep unfinished work visible", status: "Draft report",
      paragraphs: ["The April written report still described final benchmarking as pending. It separated the work already completed—research, requirements, architecture, and component planning—from physical validation. That draft is useful context for the demonstration that followed: the project was still being integrated, not a mature appliance undergoing a product launch."],
      references: [{ id: "april-draft", anchor: "Abstract; Results", label: "April draft · last modified April 23" }]
    },
    {
      anchor: "april-demonstration", date: "April 29, 2026", title: "Complete the shirt-folding proof of concept", status: "Demonstrated",
      paragraphs: ["The final report records a T-shirt fold from a wadded starting state, without manual alignment or operator intervention after loading. It identifies an Action Chunking Transformer as the demonstration policy. This established a complete physical example of the task; it did not establish a success rate across repeated trials or other garment categories."],
      references: [{ id: "final-report", anchor: "§5.1; Figure 5.1", label: "Final report · April 29 demonstration" }]
    },
    {
      anchor: "final-documentation", date: "May 8, 2026", title: "Document the outcome and the remaining gap", status: "Final report",
      paragraphs: ["The final report collects the demonstration account, CAD, wiring, calibration, policy configuration, and limitations. It closes the school project without closing the engineering problem. Pants, towels, shorts, broader lighting conditions, and repeatable success remained future validation work."],
      references: [{ id: "final-report", anchor: "§5; Appendices A.1–A.11", label: "Final engineering report" }]
    }
  ],
  architecture: {
    anchor: "system",
    lead: "The central integration problem was connecting what the cameras saw to actions the real arms could execute.",
    hardware: [
      { title: "Two arms and interchangeable tools", paragraphs: ["The documents describe six servo channels per arm, including the end effector. The paddle study uses five actuators; the claw adds another. We keep those counts separate from a claim of six independent arm joints."] },
      { title: "Several views of deformable fabric", paragraphs: ["Two arm-mounted cameras and an overhead camera provide complementary observations. Unlike a rigid part, a shirt changes shape as it is grasped, so the perception problem continues throughout the movement."] },
      { title: "Documented mechanical design", paragraphs: ["Grant's Fusion drawings describe the custom links, base, and claw. The demonstration photographs show a different visible arm structure. We present the custom CAD and the demonstration rig as distinct artifacts, rather than implying that every render depicts the photographed hardware."] }
    ],
    control: [
      { title: "Observation", paragraphs: ["The final report specifies three 320 × 240 RGB views and a 12-value joint-state vector."] },
      { title: "Learned action", paragraphs: ["Earlier proposals centered on Physical Intelligence models. The demonstrated checkpoint is identified as ACT, trained with 80 teleoperation demonstrations and 100,000 optimizer steps. Those training figures come from the final report's configuration tables."] },
      { title: "Execution", paragraphs: ["The reported 30 Hz loop sends joint targets through per-arm calibration and a Feetech serial bus. The conceptual diagrams also discuss planning and fold verification; they are broader than the reproduced inference code alone can establish."] }
    ],
    references: [{ id: "final-report", anchor: "§3.2; Appendices A.8–A.10", label: "Control, calibration, and checkpoint documentation" }]
  },
  designIterations: [
    { title: "From placement assumptions to fabric handling", paragraphs: ["A machine that requires carefully loaded clothing solves a narrower problem. That pushed our design toward coordinated grasping and camera feedback."], references: [{ id: "design-selection", anchor: "§1.1–1.4", label: "Design comparison" }] },
    { title: "From an initial price to a sourced budget", paragraphs: ["A real parts list exceeded our original target. We retained the discrepancy in the report instead of presenting the first estimate as an achieved cost."], references: [{ id: "concept-development", anchor: "Bill of Materials", label: "Budget revision" }, { id: "final-report", anchor: "§5.3", label: "Final cost discussion" }] },
    { title: "From a model family to a task-trained policy", paragraphs: ["The early plan named a foundation-model approach. By the demonstration, the report names a trained ACT checkpoint. The important outcome was a usable camera-to-action loop, not preserving the first software assumption."], references: [{ id: "december-concept", anchor: "Main concept", label: "Initial model plan" }, { id: "final-report", anchor: "Appendix A.10", label: "ACT checkpoint" }] }
  ],
  demonstration: {
    anchor: "demonstration",
    title: "A working fold, with a defined boundary",
    lead: "The April 29 result was a T-shirt proof of concept.",
    achieved: "The final report describes a fold from an unarranged starting state with no post-load assistance. Its accompanying photograph shows the rig and folded shirt.",
    boundary: "We do not present the 95% design target as a measured success rate, or the proposed 90-second target as a recorded fold time. The reviewed documentation does not provide a repeat-trial dataset. Demonstrating shirts also did not demonstrate pants, towels, or shorts.",
    references: [{ id: "final-report", anchor: "§5.1–5.5", label: "Outcome and limitations" }]
  },
  pingPong: {
    anchor: "ping-pong",
    title: "The paddle extension",
    lead: "Changing the end effector suggested another use for the arm: meeting a ball at a predicted position.",
    paragraphs: ["We explored paddle kinematics, interception, and swing constraints in the project mathematics and control-flow documentation. It was a way to study how the same mechanical platform could face a faster, more dynamic task."],
    boundary: "The hardware design, mathematical study, and simulation belong to different evidence categories. A simulated trajectory or plausible interception calculation is not a demonstrated physical rally. We do not claim autonomous table-tennis play from the recovered school documentation.",
    references: [{ id: "poster-calculations", anchor: "Page 1", label: "Paddle calculations" }, { id: "final-report", anchor: "Appendix A.3; A.11", label: "Mode and tool documentation" }]
  },
  roles: {
    anchor: "roles",
    jensen: { name: "Jensen Kohlmeyer", focus: "Software and documentation", paragraphs: ["My primary responsibilities covered camera and software integration, learned-policy work, Python, and project documentation. The proposal also assigned me the vision and coordinate-frame side of the system."] },
    grant: { name: "Grant Huffman", focus: "Mechanical design and fabrication", paragraphs: ["Grant led CAD, fabrication, and mechanical assembly, including the arm's kinematics, torque, and stability work. The final report credits him with the formal Fusion drawing package."] },
    shared: "We shared wiring, power integration, system assembly, and testing. A task boundary helped organize the work; it did not make either half of the robot an independent project.",
    references: [{ id: "expanded-proposal", anchor: "Team Responsibilities", label: "Role allocation" }, { id: "final-report", anchor: "Appendices A.2; A.7", label: "Drawing and discipline credits" }]
  },
  limitations: {
    anchor: "limitations",
    lead: "A successful demonstration is the beginning of validation, not its replacement.",
    items: [
      "Repeatability: test varied shirts over repeated trials and record both failures and successes.",
      "Generalization: expand to other garments and lighting conditions before claiming household-level reliability.",
      "System evidence: separate implemented control behavior from planned architecture, simulation, and mathematical analysis.",
      "Engineering constraints: continue checking stability, supply behavior under simultaneous motion, and the difference between component cost and a complete product cost."
    ],
    references: [{ id: "final-report", anchor: "§5.4–5.5", label: "Risks and further work" }]
  },
  nextSteps: [
    { title: "Build a measured test record", paragraphs: ["Log initial garment state, intervention, completion, timing, and failure modes so improvements can be compared honestly."] },
    { title: "Broaden the training and test conditions", paragraphs: ["Use category-specific data and varied fabric configurations instead of assuming the shirt result transfers unchanged."] },
    { title: "Validate the paddle independently", paragraphs: ["Keep simulation useful for exploration, then test perception, reachable interception, and safe motion on hardware before making a rally claim."] }
  ],
  documentation: {
    anchor: "documentation",
    title: "The engineering record",
    paragraphs: ["The final report brings the design process, reported shirt demonstration, CAD, control diagrams, and limitations together. Earlier documents are listed here to show how the project evolved; the final report is the only downloadable project document."],
    report: { label: "Read the final engineering report", url: "assets/aurora/aurora-final-engineering-report.pdf" },
    references: [{ id: "final-report", anchor: "Complete report", label: "May 8, 2026" }]
  },
  viewerCaptions: {
    physicalDemo: "Demonstration rig pictured in the final report, with the folded T-shirt. A still image records the setup and result; it does not establish repeatability.",
    customCad: "Custom AURORA arm CAD. Its visible structure differs from the physical demonstration rig; this is design geometry, not a claim that the pictured fold used this exact assembly.",
    paddleCad: "Paddle configuration explored for the ping-pong extension. This custom CAD differs from the physical laundry demonstration rig and does not document a completed rally.",
    simulation: "Saved simulation of the arm. Simulated motion illustrates the model and control exploration; it is separate from the physical shirt-folding demonstration."
  },
  sourceCatalog: [
    { id: "final-report", title: "AURORA Final Engineering Report", date: "May 8, 2026", kind: "Final report", url: "assets/aurora/aurora-final-engineering-report.pdf", note: "The downloadable record of the design, reported demonstration, and limitations." },
    { id: "december-concept", title: "Dual Robotic Arm System — Initial Concept", date: "December 12, 2025", kind: "Earlier project document" },
    { id: "problem-research", title: "Problem Selection and Background Research", date: "January 2026", kind: "Research worksheets" },
    { id: "market-research", title: "Conducting Market Research", date: "January 2026", kind: "Research plan" },
    { id: "january-proposal", title: "Written Project Proposal", date: "January 30, 2026", kind: "Proposal" },
    { id: "expanded-proposal", title: "Expanded Written Project Proposal", date: "February 1, 2026 revision", kind: "Proposal revision" },
    { id: "design-specifications", title: "Design Specifications", date: "February 5, 2026 document date", kind: "Requirements" },
    { id: "concept-development", title: "Phase 2 — Concept Development", date: "February 9, 2026 document date", kind: "Design document" },
    { id: "design-selection", title: "Selecting the Best Solution", date: "February 2026 document date", kind: "Design comparison" },
    { id: "poster-calculations", title: "Ping-Pong and Laundry Calculations", date: "April 17, 2026 PDF date", kind: "Mathematical study" },
    { id: "april-draft", title: "Dual Robotic Arm Comprehensive Written Report", date: "April 2026; revised April 23", kind: "Draft before demonstration" }
  ]
};
